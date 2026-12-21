//! Οὐχ ἓν τὸ γιγνώσκειν πόσα καὶ τὸ γιγνώσκειν ποῖα.

use super::{LabelPair, Testimony, optimize::maximize};
use crate::{CountAudit, audit_exchange, count_pair};

const EMPTY: CountAudit = CountAudit {
    maximum: true,
    fixed: true,
};

/// Ἀμφότερα τὰ ἄκρα δυνατά. Τὰ δὲ μεταξὺ οὐκ ἐξ ἀνάγκης.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::order) enum Coverage {
    Interval,
    EndpointsOnly,
}

#[derive(Debug)]
pub(in crate::order) enum Multiplicity<'a> {
    Fixed(usize),
    Variable {
        least: Endpoint<'a>,
        most: Endpoint<'a>,
        coverage: Coverage,
    },
}

/// Μένουσι πᾶσαι αἱ συζεύξεις αἱ τοῦ αὐτοῦ πλήθους ἐπ᾽ ἄκρου.
#[derive(Debug)]
pub(in crate::order) struct Endpoint<'a> {
    pub(in crate::order) count: usize,
    actions: &'a [u32],
    routes: &'a [u32],
    rows: Vec<Vec<usize>>,
    pairing: Vec<usize>,
}

impl<'a> Endpoint<'a> {
    pub(in crate::order) fn given(self) -> Testimony<'a> {
        Testimony::paired(self.actions, self.routes, self.rows, self.pairing)
    }
}

impl<'a> Testimony<'a> {
    pub(in crate::order) fn count(&self, pair: LabelPair) -> Multiplicity<'a> {
        let hit = |a: usize, r: usize| count_pair(pair, self.actions[a], self.routes[r], true);
        let prices = self.propagate(hit);
        if self.audit(&self.reference, &prices, hit).fixed {
            return Multiplicity::Fixed(total(&self.reference, hit));
        }
        Multiplicity::Variable {
            least: self.endpoint(pair, false),
            most: self.endpoint(pair, true),
            coverage: self.coverage(pair),
        }
    }

    /// Ἐὰν κατὰ θάτερον τὰ ὁμώνυμα ἀνταλλάττηται, οὐδὲν τῶν μεταξὺ λείπει.
    fn coverage(&self, pair: LabelPair) -> Coverage {
        let actions = self.actions.iter().filter(|&&x| x == pair.action).count();
        let routes = self.routes.iter().filter(|&&r| r == pair.route).count();
        let mut columns = vec![0; self.routes.len()];
        let mut uniform = true;
        for (a, row) in self.rows.iter().enumerate() {
            if self.actions[a] != pair.action {
                continue;
            }
            let mut hits = 0;
            for &r in row {
                if self.routes[r] == pair.route {
                    columns[r] += 1;
                    hits += 1;
                }
            }
            uniform &= hits == 0 || hits == routes;
        }
        if uniform || columns.into_iter().all(|n| n == 0 || n == actions) {
            Coverage::Interval
        } else {
            Coverage::EndpointsOnly
        }
    }

    /// Μία ἀρχὴ καθ᾽ ἕκαστον μέρος. Αἱ λοιπαὶ ἀνταλλαγαὶ δοκιμάζουσι τὰ εὑρεθέντα.
    fn propagate(&self, hit: impl Fn(usize, usize) -> bool) -> Vec<u32> {
        let mut price = vec![None; self.rows.len()];
        let mut todo = Vec::new();
        for (a, &root) in self.reference.iter().enumerate() {
            if price[root].is_some() {
                continue;
            }
            price[root] = Some(0_i64);
            todo.push((a, 0_i64));
            while let Some((x, value)) = todo.pop() {
                let base = value - i64::from(hit(x, self.reference[x]));
                for &r in &self.rows[x] {
                    if self.supports_edge(x, r) && price[r].is_none() {
                        let next = base + i64::from(hit(x, r));
                        price[r] = Some(next);
                        todo.push((self.owner[r], next));
                    }
                }
            }
        }
        // Ἡ διαφορὰ οὐ μείζων τῶν τοῦ δένδρου ἀκμῶν.
        let min = price.iter().flatten().min().copied().unwrap_or(0);
        price
            .into_iter()
            .map(|p| u32::try_from(p.expect("πᾶσαι αἱ ὁδοί") - min).expect("μέχρι τοῦ πλήθους"))
            .collect()
    }

    fn audit(
        &self,
        pairing: &[usize],
        prices: &[u32],
        hit: impl Fn(usize, usize) -> bool,
    ) -> CountAudit {
        let mut audit = EMPTY;
        for (a, &chosen) in pairing.iter().enumerate() {
            for &r in &self.rows[a] {
                audit = audit_exchange(
                    audit,
                    self.supports_edge(a, r),
                    prices[chosen],
                    prices[r],
                    hit(a, chosen),
                    hit(a, r),
                );
            }
        }
        audit
    }

    fn endpoint(&self, pair: LabelPair, positive: bool) -> Endpoint<'a> {
        let hit = |a: usize, r: usize| count_pair(pair, self.actions[a], self.routes[r], positive);
        let optimum = maximize(&self.rows, hit);
        let prices = &optimum.prices;
        let value = total(&optimum.chosen, hit);
        let count = if positive {
            value
        } else {
            self.rows.len() - value
        };
        let mut rows = self.rows.clone();
        for (a, &chosen) in optimum.chosen.iter().enumerate() {
            rows[a].retain(|&r| {
                let edge = audit_exchange(
                    EMPTY,
                    true,
                    prices[chosen],
                    prices[r],
                    hit(a, chosen),
                    hit(a, r),
                );
                assert!(edge.maximum, "οὐ μέγιστον");
                edge.fixed
            });
        }
        Endpoint {
            count,
            actions: self.actions,
            routes: self.routes,
            rows,
            pairing: optimum.chosen,
        }
    }
}

fn total(pairing: &[usize], hit: impl Fn(usize, usize) -> bool) -> usize {
    pairing
        .iter()
        .enumerate()
        .filter(|&(a, &r)| hit(a, r))
        .count()
}
