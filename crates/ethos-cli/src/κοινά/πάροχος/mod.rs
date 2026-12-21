#[path = "γένεσις.rs"]
mod γένεσις;

#[path = "ὅρια.rs"]
mod ὅρια;

pub(crate) use self::γένεσις::πάροχος_μετὰ_σπέρματος;
#[cfg(test)]
pub(crate) use self::γένεσις::πάροχος_μετὰ_σταθμοῦ;
