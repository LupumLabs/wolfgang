//! Πλείους οἱ τρόποι τοῦ τυχεῖν τοῦ αὐτοῦ τέλους (Γ.3 1112b15-20).

use super::{Cut, Order, matching};
use crate::{RouteSummary, Starters, StepRole, assess_step, include_route, include_starter};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum RouteError {
    Empty,
    Duplicate(u32),
    Unknown(u32),
    Cycle,
}

/// Ἑκάστη ὁδὸς ὡς δυνατὴ δίδοται. Τὰ βήματα οὐκ ἔστι φάσματα (R-44).
#[derive(Debug)]
pub(super) struct Route {
    steps: BTreeSet<u32>,
    starts: BTreeSet<u32>,
}

impl Route {
    pub(super) fn new(steps: &[u32], prerequisites: &[(u32, u32)]) -> Result<Self, RouteError> {
        Self::observed(steps, prerequisites, &[])?.ok_or(RouteError::Cycle)
    }

    /// Ἄλλο μὲν ἡ ἄτακτος ὁδός, ἄλλο δὲ τὸ μὴ συμφωνεῖν πρὸς τὰ μαρτυρούμενα.
    pub(super) fn observed(
        steps: &[u32],
        prerequisites: &[(u32, u32)],
        cuts: &[Cut<'_, u32>],
    ) -> Result<Option<Self>, RouteError> {
        if steps.is_empty() {
            return Err(RouteError::Empty);
        }
        let mut index = BTreeMap::new();
        for (i, &step) in steps.iter().enumerate() {
            if index.insert(step, i).is_some() {
                return Err(RouteError::Duplicate(step));
            }
        }
        let lookup = |step| index.get(&step).copied().ok_or(RouteError::Unknown(step));
        let mut edges = vec![Vec::new(); steps.len()];
        for &(x, y) in prerequisites {
            edges[lookup(x)?].push(lookup(y)?);
        }
        let order = Order::sort(edges).ok_or(RouteError::Cycle)?;
        let mut starts: BTreeSet<_> = order.sources.into_iter().map(|i| steps[i]).collect();
        if !cuts.is_empty() {
            let mut graph = order.successors;
            let indices = |xs: &[u32]| {
                xs.iter()
                    .copied()
                    .map(lookup)
                    .collect::<Result<Vec<_>, _>>()
            };
            for cut in cuts {
                Order::mark(&mut graph, &indices(cut.before)?, indices(cut.after)?);
                // Ἐὰν μηδὲν πρότερον δέῃ, ἐξ ἀρχῆς ἡ τομή.
                if !cut.before.is_empty() {
                    for x in cut.after {
                        starts.remove(x);
                    }
                }
            }
            if Order::sort(graph).is_none() {
                return Ok(None);
            }
        }
        Ok(Some(Self {
            steps: index.into_keys().collect(),
            starts,
        }))
    }

    pub(super) fn starters(&self) -> impl ExactSizeIterator<Item = u32> + '_ {
        self.starts.iter().copied()
    }
}

pub(super) fn role(routes: &[Route], step: u32) -> StepRole {
    let summary = routes.iter().fold(RouteSummary::default(), |prior, route| {
        let starts = route.starts.contains(&step);
        let rival = route.starts.len() > usize::from(starts);
        include_route(prior, route.steps.contains(&step), starts, rival)
    });
    assess_step(summary)
}

fn incidence(routes: &[Route]) -> BTreeMap<u32, Vec<usize>> {
    let mut incident = BTreeMap::<_, Vec<usize>>::new();
    for (i, route) in routes.iter().enumerate() {
        for step in route.starters() {
            incident.entry(step).or_default().push(i);
        }
    }
    incident
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Independent {
    Witness(BTreeMap<u32, usize>),
    TooFewRoutes(BTreeSet<u32>),
}

/// Ἄλλη ὁδὸς ἑκάστῳ πρώτῳ βήματι, ἢ πλείω βήματα τῶν ὁδῶν αἳ δέχονται αὐτά.
pub(super) fn independent(routes: &[Route]) -> Independent {
    let (steps, rows): (Vec<_>, Vec<_>) = incidence(routes).into_iter().unzip();
    match matching::cover(&rows, routes.len()) {
        Ok(chosen) => Independent::Witness(steps.into_iter().zip(chosen).collect()),
        Err(shortage) => {
            Independent::TooFewRoutes(shortage.requests.into_iter().map(|i| steps[i]).collect())
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Priority {
    LowToHigh(Vec<u32>),
    Obstruction(BTreeSet<u32>),
}

/// Ὃ μόνον λείπεται ἐν μιᾷ ὁδῷ, τοῦτο ἔσχατον ἔξεστι τάξαι.
pub(super) fn common_priority(routes: &[Route]) -> Priority {
    let mut incident = incidence(routes);
    let mut counts = Vec::with_capacity(routes.len());
    let mut ready = VecDeque::new();
    for (i, route) in routes.iter().enumerate() {
        counts.push(route.starts.len());
        if route.starts.len() == 1 {
            ready.push_back(i);
        }
    }
    let mut low_to_high = Vec::with_capacity(incident.len());
    while let Some(i) = ready.pop_front() {
        if counts[i] == 0 {
            continue;
        }
        let sole = routes[i].starters().fold(Starters::None, |prior, x| {
            include_starter(prior, x, incident.contains_key(&x))
        });
        let Starters::Sole(x) = sole else {
            unreachable!("ἓν μόνον λείπεται")
        };
        low_to_high.push(x);
        for j in incident.remove(&x).expect("λείπεται τὸ βῆμα") {
            counts[j] -= 1;
            if counts[j] == 1 {
                ready.push_back(j);
            }
        }
    }
    if incident.is_empty() {
        Priority::LowToHigh(low_to_high)
    } else {
        Priority::Obstruction(incident.into_keys().collect())
    }
}
