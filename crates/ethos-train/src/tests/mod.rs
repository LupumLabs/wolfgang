#[path = "βελτίωσις/mod.rs"]
mod βελτίωσις;

#[path = "σημεῖον/mod.rs"]
mod σημεῖον;

#[path = "διαμόρφωσις.rs"]
mod διαμόρφωσις;

use crate::TrainConfig;

fn δοκιμαστικὴ_διαμόρφωσις() -> TrainConfig {
    TrainConfig::new(60, 1e-2, 8, 7).expect("κυρία διαμόρφωσις")
}
