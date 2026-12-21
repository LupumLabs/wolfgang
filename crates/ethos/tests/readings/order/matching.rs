//! Καθ᾽ ἕκαστον τῶν αἰτουμένων ἓν ἴδιον δοτέον, ἢ δηλωτέον οἷς οὐχ ἱκανὰ τὰ ὑπάρχοντα.

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Shortage {
    pub(super) requests: Vec<usize>,
    pub(super) neighbours: Vec<usize>,
}

/// Οἱ ἀριθμοὶ τῶν στηλῶν ἤδη ἐξητασμένοι. Οὐ δεῖ τὰς στήλας πάσας λαβεῖν.
pub(super) fn cover(rows: &[Vec<usize>], columns: usize) -> Result<Vec<usize>, Shortage> {
    let mut owner: Vec<Option<usize>> = vec![None; columns];
    let mut chosen = vec![0; rows.len()];
    let mut parent = vec![None; rows.len()];
    let mut queue = Vec::new();
    for root in 0..rows.len() {
        queue.push(root);
        let mut head = 0;
        let (mut x, mut j) = 'search: loop {
            let Some(&row) = queue.get(head) else {
                // Πλὴν τῆς ἀρχῆς ἕκαστος διὰ τῆς ἑαυτοῦ στήλης ἧκεν.
                let neighbours = queue[1..].iter().map(|&i| chosen[i]).collect();
                return Err(Shortage {
                    requests: queue,
                    neighbours,
                });
            };
            head += 1;
            for &column in &rows[row] {
                let Some(other) = owner[column] else {
                    break 'search (row, column);
                };
                if parent[other].is_none() {
                    parent[other] = Some(row);
                    queue.push(other);
                }
            }
        };
        loop {
            owner[j] = Some(x);
            let old = std::mem::replace(&mut chosen[x], j);
            let Some(prev) = parent[x] else { break };
            (x, j) = (prev, old);
        }
        for row in queue.drain(..) {
            parent[row] = None;
        }
    }
    Ok(chosen)
}
