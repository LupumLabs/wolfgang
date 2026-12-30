use std::{fmt, sync::mpsc, time::Duration};

use crate::{Extent, Mode, Raster, SHADER, View};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GpuError {
    Adapter,
    Device,
    Validation,
    OutOfMemory,
    Internal,
    Submission,
    Readback,
    Retired,
}

impl fmt::Display for GpuError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Adapter => "no compatible GPU adapter is available",
            Self::Device => "GPU device initialization failed",
            Self::Validation => "trusted GPU pipeline validation failed",
            Self::OutOfMemory => "GPU allocation failed",
            Self::Internal => "GPU backend failed",
            Self::Submission => "GPU submission failed or exceeded five seconds",
            Self::Readback => "GPU pixel readback failed",
            Self::Retired => "renderer was retired after a failed submission",
        })
    }
}
impl std::error::Error for GpuError {}

/// Serial offscreen renderer. An uncertain submission permanently retires it.
///
/// This blocking readback adapter belongs on a host work lane, never the editor
/// frame. Alma's UI adapter consumes the same model and filter kernel.
pub struct Renderer {
    session: Option<Session>,
}

struct Session {
    device: wgpu::Device,
    queue: wgpu::Queue,
    pipeline: wgpu::ComputePipeline,
}

impl Renderer {
    /// Requests only baseline GPU features; no window or filesystem is involved.
    ///
    /// # Errors
    /// Reports unavailable hardware, device failure, or shader validation failure.
    pub async fn new() -> Result<Self, GpuError> {
        // No wgpu handle lives across an await: proving `Send` through
        // wgpu-core's registries exceeds the recursion limit (rust-lang/rust#159228).
        let adapter = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle())
            .request_adapter(&wgpu::RequestAdapterOptions::default());
        let device = adapter
            .await
            .map_err(|_| GpuError::Adapter)?
            .request_device(&wgpu::DeviceDescriptor {
                label: Some("kalos display"),
                memory_hints: wgpu::MemoryHints::MemoryUsage,
                ..Default::default()
            });
        let (device, queue) = device.await.map_err(|_| GpuError::Device)?;
        let scopes = scopes(&device);
        let shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("kalos catalogue"),
            source: wgpu::ShaderSource::Wgsl(SHADER.into()),
        });
        let pipeline = device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
            label: Some("kalos display"),
            layout: None,
            module: &shader,
            entry_point: Some("main"),
            compilation_options: wgpu::PipelineCompilationOptions::default(),
            cache: None,
        });
        check_scopes(scopes)?;
        Ok(Self {
            session: Some(Session {
                device,
                queue,
                pipeline,
            }),
        })
    }

    /// Resamples the crop into the requested extent using one finite shader pass.
    /// Color effects operate on sRGB-encoded channels; interpolation uses
    /// premultiplied alpha so transparent texels cannot introduce colored fringes.
    ///
    /// # Errors
    /// On GPU failure no pixels escape, and subsequent calls return `Retired`.
    pub fn render(
        &mut self,
        view: View<'_>,
        output: Extent,
        mode: Mode,
    ) -> Result<Raster, GpuError> {
        let session = self.session.take().ok_or(GpuError::Retired)?;
        let result = session.render(view, output, mode);
        if result.is_ok() {
            self.session = Some(session);
        } else {
            session.device.destroy();
        }
        result
    }
}

fn scopes(device: &wgpu::Device) -> [wgpu::ErrorScopeGuard; 3] {
    [
        device.push_error_scope(wgpu::ErrorFilter::Internal),
        device.push_error_scope(wgpu::ErrorFilter::OutOfMemory),
        device.push_error_scope(wgpu::ErrorFilter::Validation),
    ]
}

fn check_scopes(scopes: [wgpu::ErrorScopeGuard; 3]) -> Result<(), GpuError> {
    // Drain every scope; backend failures take precedence over validation.
    let mut result = Ok(());
    for scope in scopes.into_iter().rev() {
        if let Some(error) = futures_lite::future::block_on(scope.pop()) {
            result = Err(match error {
                wgpu::Error::OutOfMemory { .. } => GpuError::OutOfMemory,
                wgpu::Error::Validation { .. } => GpuError::Validation,
                wgpu::Error::Internal { .. } => GpuError::Internal,
            });
        }
    }
    result
}

impl Session {
    fn render(&self, view: View<'_>, output: Extent, mode: Mode) -> Result<Raster, GpuError> {
        let scopes = scopes(&self.device);
        let result = self.submit(view, output, mode);
        check_scopes(scopes)?;
        result
    }

    fn upload(&self, view: View<'_>) -> wgpu::Texture {
        let source = view.source.extent();
        let size = wgpu::Extent3d {
            width: source.width(),
            height: source.height(),
            depth_or_array_layers: 1,
        };
        let texture = self.device.create_texture(&wgpu::TextureDescriptor {
            label: Some("kalos source"),
            size,
            mip_level_count: 1,
            sample_count: 1,
            dimension: wgpu::TextureDimension::D2,
            format: wgpu::TextureFormat::Rgba8Unorm,
            usage: wgpu::TextureUsages::TEXTURE_BINDING | wgpu::TextureUsages::COPY_DST,
            view_formats: &[],
        });
        self.queue.write_texture(
            texture.as_image_copy(),
            view.source.rgba(),
            wgpu::TexelCopyBufferLayout {
                offset: 0,
                bytes_per_row: Some(source.width() * 4),
                rows_per_image: Some(source.height()),
            },
            size,
        );
        texture
    }

    fn submit(&self, view: View<'_>, output: Extent, mode: Mode) -> Result<Raster, GpuError> {
        let texture = self.upload(view);
        let settings = view
            .shader_uniform(output, mode)
            .map(|words| words.map(u32::to_le_bytes));
        let uniform = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("kalos settings"),
            size: 32,
            usage: wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        self.queue
            .write_buffer(&uniform, 0, settings.as_flattened().as_flattened());
        let byte_len = output.byte_len() as u64;
        let pixels = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("kalos output"),
            size: byte_len,
            usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });
        let readback = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("kalos readback"),
            size: byte_len,
            usage: wgpu::BufferUsages::COPY_DST | wgpu::BufferUsages::MAP_READ,
            mapped_at_creation: false,
        });
        let texture_view = texture.create_view(&wgpu::TextureViewDescriptor::default());
        let bindings = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: Some("kalos bindings"),
            layout: &self.pipeline.get_bind_group_layout(0),
            entries: &[
                wgpu::BindGroupEntry {
                    binding: 0,
                    resource: wgpu::BindingResource::TextureView(&texture_view),
                },
                wgpu::BindGroupEntry {
                    binding: 1,
                    resource: uniform.as_entire_binding(),
                },
                wgpu::BindGroupEntry {
                    binding: 2,
                    resource: pixels.as_entire_binding(),
                },
            ],
        });
        let mut encoder = self
            .device
            .create_command_encoder(&wgpu::CommandEncoderDescriptor::default());
        {
            let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor::default());
            pass.set_pipeline(&self.pipeline);
            pass.set_bind_group(0, &bindings, &[]);
            pass.dispatch_workgroups(output.width().div_ceil(8), output.height().div_ceil(8), 1);
        }
        encoder.copy_buffer_to_buffer(&pixels, 0, &readback, 0, byte_len);
        let submission = self.queue.submit([encoder.finish()]);
        let (sender, receiver) = mpsc::sync_channel(1);
        readback.map_async(wgpu::MapMode::Read, .., move |result| {
            let _ = sender.send(result);
        });
        if self
            .device
            .poll(wgpu::PollType::Wait {
                submission_index: Some(submission),
                timeout: Some(Duration::from_secs(5)),
            })
            .is_err()
        {
            readback.unmap();
            return Err(GpuError::Submission);
        }
        // poll invokes the callback before returning; no second blocking wait.
        if !matches!(receiver.try_recv(), Ok(Ok(()))) {
            readback.unmap();
            return Err(GpuError::Readback);
        }
        let rgba = readback.get_mapped_range(..).to_vec();
        readback.unmap();
        Raster::new(output, rgba).map_err(|_| GpuError::Readback)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires a real GPU; run explicitly for device-loss acceptance"]
    fn failed_device_retires_the_renderer() {
        let mut renderer = futures_lite::future::block_on(Renderer::new()).unwrap();
        renderer.session.as_ref().unwrap().device.destroy();
        let extent = Extent::new(1, 1).unwrap();
        let raster = Raster::new(extent, vec![255; 4]).unwrap();
        assert!(
            renderer
                .render(raster.view(), extent, Mode::Original)
                .is_err()
        );
        assert_eq!(
            renderer
                .render(raster.view(), extent, Mode::Original)
                .unwrap_err(),
            GpuError::Retired
        );
    }
}
