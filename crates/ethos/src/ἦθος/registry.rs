extern crate alloc;

use alloc::vec::Vec;

use super::ΔημοσίαΚλείς;

pub(in crate::ἦθος) fn first_by_key<T>(
    entries: impl IntoIterator<Item = (ΔημοσίαΚλείς, T)>,
) -> Vec<(ΔημοσίαΚλείς, T)> {
    let mut unique = Vec::new();
    for entry in entries {
        if unique.iter().all(|(key, _)| key != &entry.0) {
            unique.push(entry);
        }
    }
    unique
}

#[cfg(test)]
mod tests {
    use super::first_by_key;
    use crate::ἦθος::ἸδίαΚλείς;

    #[test]
    fn repeated_keys_retain_only_the_first_entry() {
        let alpha = ἸδίαΚλείς::ἀπὸ_σπέρματος([1; 32]).δημοσία();
        let beta = ἸδίαΚλείς::ἀπὸ_σπέρματος([2; 32]).δημοσία();

        let unique = first_by_key([(alpha, 1), (beta, 2), (alpha, 3), (beta, 4)]);

        assert_eq!(unique.as_slice(), &[(alpha, 1), (beta, 2)]);
    }
}
