//! Ὁ μὲν τὰ πρῶτα μαρτυρεῖ, ὁ δὲ τὰς ὁδούς· ἄδηλον δὲ τί ποίᾳ συνέζευκται
//! (Γ.1 1111a1-7, Γ.3 1112b15-25).

use super::{
    deliberation::Route,
    matching::{Shortage, cover},
};
use crate::{LabelPair, LinkEvidence, assess_link};
use std::collections::{BTreeMap, BTreeSet};

pub(super) use counts::{Coverage, Multiplicity};

#[path = "counts.rs"]
mod counts;
#[path = "optimize.rs"]
mod optimize;
#[path = "tests.rs"]
mod tests;

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Error {
    Unequal { actions: usize, routes: usize },
    RouteCount { names: usize, ways: usize },
    TooMany(usize),
    UnknownAction(usize),
    UnknownRoute(usize),
    Inconsistent(Shortage),
}

/// Τὰ ὀνόματα ἐνδέχεται τὰ αὐτὰ εἶναι. Ὁ δὲ ἀριθμὸς ἑκάστην μαρτυρίαν διακρίνει.
#[derive(Debug)]
pub(super) struct Testimony<'a> {
    actions: &'a [u32],
    routes: &'a [u32],
    rows: Vec<Vec<usize>>,
    reference: Vec<usize>,
    owner: Vec<usize>,
    blocks: Blocks,
}

impl<'a> Testimony<'a> {
    pub(super) fn new(
        actions: &'a [u32],
        routes: &'a [u32],
        links: impl IntoIterator<Item = (usize, usize)>,
    ) -> Result<Self, Error> {
        let mut rows = empty_rows(actions, routes)?;
        let mut unique = BTreeSet::new();
        for (a, r) in links {
            check(rows.len(), a, r)?;
            unique.insert((a, r));
        }
        for (a, r) in unique {
            rows[a].push(r);
        }
        Self::solve(actions, routes, rows)
    }

    /// Τὰ πρῶτα τὰ καθ᾽ ἑκάστην ὁδόν, ἐξ ὧν ἄρχεσθαι ἐνδέχεται.
    pub(super) fn from_routes(
        actions: &'a [u32],
        routes: &'a [u32],
        ways: &[Route],
    ) -> Result<Self, Error> {
        if ways.len() != routes.len() {
            return Err(Error::RouteCount {
                names: routes.len(),
                ways: ways.len(),
            });
        }
        let mut rows = empty_rows(actions, routes)?;
        let mut index = BTreeMap::<u32, Vec<usize>>::new();
        for (i, &x) in actions.iter().enumerate() {
            index.entry(x).or_default().push(i);
        }
        // Ἑκάστη ὁδὸς ἅπαξ, κατὰ τάξιν.
        for (r, way) in ways.iter().enumerate() {
            for step in way.starters() {
                if let Some(indices) = index.get(&step) {
                    for &a in indices {
                        rows[a].push(r);
                    }
                }
            }
        }
        Self::solve(actions, routes, rows)
    }

    fn solve(actions: &'a [u32], routes: &'a [u32], rows: Vec<Vec<usize>>) -> Result<Self, Error> {
        let reference = cover(&rows, routes.len()).map_err(Error::Inconsistent)?;
        Ok(Self::paired(actions, routes, rows, reference))
    }

    fn paired(
        actions: &'a [u32],
        routes: &'a [u32],
        rows: Vec<Vec<usize>>,
        reference: Vec<usize>,
    ) -> Self {
        let mut owner = vec![0; routes.len()];
        for (a, &r) in reference.iter().enumerate() {
            owner[r] = a;
        }
        let blocks = Blocks::new(&rows, &owner);
        Self {
            actions,
            routes,
            rows,
            reference,
            owner,
            blocks,
        }
    }

    /// Οὐκ ἀρκεῖ δυνατὸν εἶναι χωρὶς ἕκαστον.
    pub(super) fn requiring(&self, links: &[(usize, usize)]) -> Result<Self, Error> {
        let mut rows = self.rows.clone();
        for &(a, r) in links {
            check(rows.len(), a, r)?;
            rows[a].retain(|&other| other == r);
        }
        Self::solve(self.actions, self.routes, rows)
    }

    pub(super) fn link(&self, a: usize, r: usize) -> Result<LinkEvidence, Error> {
        check(self.rows.len(), a, r)?;
        Ok(self.classify(a, r, self.rows[a].binary_search(&r).is_ok()))
    }

    /// Αἱ δυναταὶ ὁδοὶ τῇδε τῇ πράξει, κἂν ταὐτὸν ὄνομα ἔχωσιν.
    pub(super) fn possible_routes(
        &self,
        a: usize,
    ) -> Result<impl Iterator<Item = (usize, u32)> + '_, Error> {
        let row = self.rows.get(a).ok_or(Error::UnknownAction(a))?;
        Ok(row
            .iter()
            .copied()
            .filter(move |&r| self.supports_edge(a, r))
            .map(|r| (r, self.routes[r])))
    }

    /// Καὶ ὅσα κατὰ μόνας μὲν ἐνδέχεται, ἅμα δὲ τοῖς ἄλλοις οὔ.
    pub(super) fn links(&self) -> impl Iterator<Item = (usize, usize, LinkEvidence)> + '_ {
        self.rows
            .iter()
            .enumerate()
            .flat_map(move |(a, row)| row.iter().map(move |&r| (a, r, self.classify(a, r, true))))
    }

    fn classify(&self, a: usize, r: usize, admitted: bool) -> LinkEvidence {
        let block = self.blocks.id[a];
        assess_link(
            admitted,
            self.supports_edge(a, r),
            self.blocks.sizes[block] == 1,
        )
    }

    fn supports_edge(&self, a: usize, r: usize) -> bool {
        self.blocks.id[a] == self.blocks.id[self.owner[r]]
    }
}

fn empty_rows(actions: &[u32], routes: &[u32]) -> Result<Vec<Vec<usize>>, Error> {
    let n = actions.len();
    if n != routes.len() {
        return Err(Error::Unequal {
            actions: n,
            routes: routes.len(),
        });
    }
    // Ἐν τῇ ἀποδείξει οἱ ἀριθμοὶ τῶν ἑκάστων μέχρι τοῦ πλήθους αὔξονται.
    u32::try_from(n).map_err(|_| Error::TooMany(n))?;
    Ok(vec![Vec::new(); n])
}

fn check(n: usize, a: usize, r: usize) -> Result<(), Error> {
    if a >= n {
        Err(Error::UnknownAction(a))
    } else if r >= n {
        Err(Error::UnknownRoute(r))
    } else {
        Ok(())
    }
}

/// Ἀντιστρέφεται ἡ ὁδὸς ἐντὸς ἑκάστου μέρους μόνον.
#[derive(Debug)]
struct Blocks {
    id: Vec<usize>,
    sizes: Vec<usize>,
}

impl Blocks {
    fn new(rows: &[Vec<usize>], owner: &[usize]) -> Self {
        let n = rows.len();
        let mut reverse = vec![Vec::new(); n];
        let mut seen = vec![false; n];
        let mut finished = Vec::with_capacity(n);
        let mut stack = Vec::new();
        for root in 0..n {
            if seen[root] {
                continue;
            }
            seen[root] = true;
            stack.push((root, rows[root].iter()));
            while let Some((a, edges)) = stack.last_mut() {
                if let Some(&r) = edges.next() {
                    let b = owner[r];
                    reverse[b].push(*a);
                    if !seen[b] {
                        seen[b] = true;
                        stack.push((b, rows[b].iter()));
                    }
                } else {
                    finished.push(*a);
                    stack.pop();
                }
            }
        }
        let mut id = vec![0; n];
        let mut sizes = Vec::new();
        let mut todo = Vec::new();
        for root in finished.into_iter().rev() {
            if !seen[root] {
                continue;
            }
            seen[root] = false;
            let mut size = 0;
            todo.push(root);
            while let Some(x) = todo.pop() {
                id[x] = sizes.len();
                size += 1;
                for &y in &reverse[x] {
                    if seen[y] {
                        seen[y] = false;
                        todo.push(y);
                    }
                }
            }
            sizes.push(size);
        }
        Self { id, sizes }
    }
}
