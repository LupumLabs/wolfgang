//! Ἐπὶ ἑκατέρου τῶν ἄκρων ζητοῦμεν μίαν σύζευξιν καὶ τοὺς ἀριθμοὺς
//! οἳ μαρτυροῦσιν ὅτι πλείω οὐκ ἔστι λαβεῖν.

use std::{cmp::Reverse, collections::BinaryHeap};

pub(super) struct Optimum {
    pub(super) chosen: Vec<usize>,
    pub(super) prices: Vec<u32>,
}

/// Ἡ σύζευξις ἤδη δυνατὴ δέδεικται. Ζητεῖται τὸ ἐλάχιστον τῶν μὴ αἱρετῶν.
pub(super) fn maximize(rows: &[Vec<usize>], reward: impl Fn(usize, usize) -> bool) -> Optimum {
    let n = rows.len();
    let cost = |a, r| u64::from(!reward(a, r));
    let mut owner: Vec<Option<usize>> = vec![None; n];
    let mut chosen = vec![0; n];
    let mut price = vec![0_u64; n];

    let mut parent = vec![0; n];
    let mut distance = vec![u64::MAX; n];
    let mut reached = Vec::new();
    let mut settled = Vec::new();
    let mut heap = BinaryHeap::new();
    for root in 0..n {
        let mut a = root;
        let mut path = 0;
        let (mut free, length) = loop {
            // Τὸ ὑπερέχον ἀεὶ μὴ ἔλαττον τοῦ μηδενός, ἐπὶ δὲ τῶν συνεζευγμένων ἴσον.
            let base = if a == root {
                0
            } else {
                cost(a, chosen[a]) + price[chosen[a]]
            };
            for &r in &rows[a] {
                let slack = (cost(a, r) + price[r]) - base;
                let next = path + slack;
                if next < distance[r] {
                    if distance[r] == u64::MAX {
                        reached.push(r);
                    }
                    parent[r] = a;
                    distance[r] = next;
                    heap.push(Reverse((next, owner[r].is_some(), r)));
                }
            }
            let (d, r) = loop {
                let Reverse((d, _, r)) = heap.pop().expect("ἔστι σύζευξις");
                if d == distance[r] {
                    break (d, r);
                }
            };
            let Some(other) = owner[r] else { break (r, d) };
            settled.push(r);
            (a, path) = (other, d);
        };

        for r in settled.drain(..) {
            price[r] += length - distance[r];
        }
        loop {
            let row = parent[free];
            owner[free] = Some(row);
            let old = std::mem::replace(&mut chosen[row], free);
            if row == root {
                break;
            }
            free = old;
        }
        heap.clear();
        for r in reached.drain(..) {
            distance[r] = u64::MAX;
        }
    }
    // Ἡ αὔξησις ἑκάστου οὐ μείζων τῆς τοῦ ὅλου, τὸ δὲ ὅλον μέχρι τοῦ πλήθους.
    let prices = price
        .into_iter()
        .map(|p| u32::try_from(p).expect("μέχρι τοῦ πλήθους"))
        .collect();
    Optimum { chosen, prices }
}
