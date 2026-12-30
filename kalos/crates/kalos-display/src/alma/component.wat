;; Kalos registers the fixed host provider once. It observes no editor data.
(module
  (import "cm32p2|alma:editor/host@0.2" "finder-preview-image"
    (func $register (param i32)))
  (import "cm32p2|alma:editor/host@0.2" "view-handle_drop"
    (func $drop_view (param i32)))
  (import "cm32p2|alma:editor/host@0.2" "buffer-handle_drop"
    (func $drop_buffer (param i32)))
  (memory (export "memory") 1)
  (global $registered (mut i32) (i32.const 0))
  (func (export "cm32p2||load")
    (global.set $registered (i32.const 0)))
  (func (export "cm32p2||update") (param $view i32) (param $buffer i32)
    (if (i32.eqz (global.get $registered))
      (then
        (call $register (i32.const 1))
        (global.set $registered (i32.const 1))))
    (call $drop_view (local.get $view))
    (call $drop_buffer (local.get $buffer)))
)
