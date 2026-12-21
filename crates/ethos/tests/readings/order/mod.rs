//! Τὰ ἐξ ἀνάγκης πρότερα καὶ τὰ καθ᾽ ἑκάστην τάξιν (Γ.3 1112b15-25, Ι.1 1164b15-21).

use super::{OrderAnswer, cut_conflicts, observe_order, propagate_order};
use std::{cmp::Reverse, collections::BinaryHeap};

#[path = "deliberation.rs"]
mod deliberation;
#[path = "display.rs"]
mod display;
#[path = "matching.rs"]
mod matching;
#[path = "testimony/mod.rs"]
mod testimony;
#[path = "tests.rs"]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OrderError {
    Unknown(usize),
    Cycle,
}

#[derive(Clone, Copy, Debug)]
struct Cut<'a, Id = usize> {
    before: &'a [Id],
    after: &'a [Id],
}

#[derive(Clone, Copy, Debug)]
struct Query<'a> {
    cut: Cut<'a>,
    first: usize,
    second: usize,
}

#[derive(Debug)]
struct Order {
    successors: Vec<Vec<usize>>,
    linear: Vec<usize>,
    sources: Vec<usize>,
}

#[derive(Debug, PartialEq, Eq)]
struct Arrangement {
    reports: Vec<usize>,
    prefixes: Vec<usize>,
}

impl Order {
    fn new(size: u16, edges: &[(usize, usize)]) -> Result<Self, OrderError> {
        let size = usize::from(size);
        let mut successors = vec![Vec::new(); size];
        for &(x, y) in edges {
            if y >= size {
                return Err(OrderError::Unknown(y));
            }
            successors.get_mut(x).ok_or(OrderError::Unknown(x))?.push(y);
        }
        Self::sort(successors).ok_or(OrderError::Cycle)
    }

    /// Ἡ τῶν ἀριθμῶν τάξις μίαν μόνον τῶν δυνατῶν τάξεων δείκνυσιν.
    fn sort(successors: Vec<Vec<usize>>) -> Option<Self> {
        let n = successors.len();
        let mut pending = vec![0_usize; n];
        for &to in successors.iter().flatten() {
            pending[to] += 1;
        }
        let sources: Vec<_> = (0..n).filter(|&x| pending[x] == 0).collect();
        let mut ready: BinaryHeap<_> = sources.iter().copied().map(Reverse).collect();
        let mut linear = Vec::with_capacity(n);
        while let Some(Reverse(x)) = ready.pop() {
            linear.push(x);
            for &y in &successors[x] {
                pending[y] -= 1;
                if pending[y] == 0 {
                    ready.push(Reverse(y));
                }
            }
        }
        (linear.len() == n).then_some(Self {
            successors,
            linear,
            sources,
        })
    }

    fn check(&self, cut: Cut<'_>) -> Result<(), OrderError> {
        for &x in cut.before.iter().chain(cut.after) {
            if x >= self.successors.len() {
                return Err(OrderError::Unknown(x));
            }
        }
        Ok(())
    }

    fn mark(graph: &mut Vec<Vec<usize>>, before: &[usize], after: Vec<usize>) {
        let marker = graph.len();
        graph.push(after);
        for &x in before {
            graph[x].push(marker);
        }
    }

    /// Μία τάξις, ἴδιος δὲ ἑκάστῳ ὁ χρόνος τῆς λήψεως.
    fn arrange(&self, cuts: &[Cut<'_>]) -> Result<Option<Arrangement>, OrderError> {
        let n = self.successors.len();
        let mut graph = self.successors.clone();
        graph.reserve(cuts.len());
        for &cut in cuts {
            self.check(cut)?;
            Self::mark(&mut graph, cut.before, cut.after.to_vec());
        }
        let Some(order) = Self::sort(graph) else {
            return Ok(None);
        };
        let mut reports = Vec::with_capacity(n);
        let mut prefixes = vec![0; cuts.len()];
        for x in order.linear {
            if x < n {
                reports.push(x);
            } else {
                prefixes[x - n] = reports.len();
            }
        }
        Ok(Some(Arrangement { reports, prefixes }))
    }

    /// Ἕκαστον ζήτημα καθ᾽ αὑτό. Τὰ αὐτὰ τόξα ἅπαξ καθ᾽ ἑκατέραν φοράν.
    fn observe<'a>(
        &'a self,
        queries: &'a [Query<'a>],
    ) -> Result<impl Iterator<Item = OrderAnswer> + 'a, OrderError> {
        for query in queries {
            self.check(query.cut)?;
            for x in [query.first, query.second] {
                if x >= self.successors.len() {
                    return Err(OrderError::Unknown(x));
                }
            }
        }
        Ok(queries
            .chunks(u64::BITS as usize)
            .flat_map(|block| self.batch(block)))
    }

    fn batch<'a>(&self, block: &'a [Query<'a>]) -> impl Iterator<Item = OrderAnswer> + 'a {
        let n = self.successors.len();
        let mut before = vec![0; n];
        let mut after = vec![0; n];
        let mut reached = vec![0; n];
        for (lane, query) in block.iter().enumerate() {
            let mask = 1_u64 << lane;
            reached[query.first] |= mask;
            for &x in query.cut.before {
                before[x] |= mask;
            }
            for &x in query.cut.after {
                after[x] |= mask;
            }
        }
        for &x in &self.linear {
            for &y in &self.successors[x] {
                reached[y] = propagate_order(reached[y], reached[x]);
                after[y] = propagate_order(after[y], after[x]);
            }
        }
        for &x in self.linear.iter().rev() {
            for &y in &self.successors[x] {
                before[x] = propagate_order(before[x], before[y]);
            }
        }
        let blocked = before
            .iter()
            .zip(&after)
            .fold(0, |prior, (&b, &a)| cut_conflicts(prior, b, a));
        block.iter().enumerate().map(move |(lane, q)| {
            let mask = 1_u64 << lane;
            observe_order(
                blocked & mask != 0,
                reached[q.second] & mask != 0,
                before[q.first] & mask != 0,
                after[q.second] & mask != 0,
            )
        })
    }
}
