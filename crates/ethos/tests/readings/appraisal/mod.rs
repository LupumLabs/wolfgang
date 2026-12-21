//! Ὅροι τῶν χρόνων περὶ ὧν ἄδηλον πότε ἔλαβεν (Ι.1 1164b15-21).

use super::{
    AppraisalAnswer, AppraisalFact, AppraisalPath, CutRange, CutRequest, appraisal_fits,
    appraisal_limits, appraisal_step, assess_appraisal,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Pair {
    prior: u16,
    later: u16,
}

type Claim = (Pair, AppraisalFact);

fn direction(fact: AppraisalFact, prior: usize, later: usize) -> (usize, usize) {
    match fact {
        AppraisalFact::Required => (later, prior),
        AppraisalFact::Forbidden => (prior, later),
    }
}

#[derive(Clone, Copy, Debug)]
struct Table {
    priors: u16,
    laters: u16,
}

impl Table {
    fn indices(self, pair: Pair) -> Option<(usize, usize)> {
        (pair.prior < self.priors && pair.later < self.laters).then(|| {
            (
                usize::from(pair.prior),
                usize::from(self.priors) + usize::from(pair.later),
            )
        })
    }

    fn analyze(self, claims: &[Claim]) -> Result<Analysis, EvidenceError> {
        let size = usize::from(self.priors) + usize::from(self.laters);
        let mut edges = vec![Vec::new(); size];
        for &claim @ (pair, fact) in claims {
            let (prior, later) = self.indices(pair).ok_or(EvidenceError::Outside(pair))?;
            let (from, to) = direction(fact, prior, later);
            edges[from].push(Edge { to, claim });
        }

        let graph = Dag::new(edges).map_err(EvidenceError::Cycle)?;
        let mut incoming = vec![0; size];
        // Οὐδεμία ὁδὸς πλείους τῶν στηλῶν ἔχει τὰς αὐξήσεις.
        graph.propagate(&mut incoming).expect("ἄκυκλος ἡ ὁδός");
        let mut outgoing = vec![0; size];
        for &from in graph.order.iter().rev() {
            for edge in &graph.edges[from] {
                let cost = edge.advance(outgoing[edge.to]).expect("ἄκυκλος ἡ ὁδός");
                outgoing[from] = outgoing[from].max(cost);
            }
        }
        let minimum = incoming.iter().copied().max().unwrap_or(0);
        let trace = graph.longest_trace(&outgoing, minimum);
        Ok(Analysis {
            table: self,
            graph,
            incoming,
            outgoing,
            minimum,
            trace,
        })
    }
}

#[derive(Debug, PartialEq, Eq)]
enum EvidenceError {
    Outside(Pair),
    Cycle(Vec<Claim>),
}

#[derive(Clone, Copy, Debug)]
struct Edge {
    to: usize,
    claim: Claim,
}

impl Edge {
    fn advance(self, level: u32) -> Option<u32> {
        appraisal_step(self.claim.1, level)
    }
}

#[derive(Debug)]
struct Dag {
    edges: Vec<Vec<Edge>>,
    order: Vec<usize>,
}

impl Dag {
    fn new(edges: Vec<Vec<Edge>>) -> Result<Self, Vec<Claim>> {
        #[derive(Clone, Copy)]
        enum Visit {
            Unseen,
            Active(usize),
            Done,
        }

        let mut state = vec![Visit::Unseen; edges.len()];
        let mut stack = Vec::new();
        let mut order = Vec::with_capacity(edges.len());
        for root in 0..edges.len() {
            if !matches!(state[root], Visit::Unseen) {
                continue;
            }
            stack.push((root, 0));
            state[root] = Visit::Active(0);
            while let Some((from, next)) = stack.last_mut() {
                let Some(edge) = edges[*from].get(*next) else {
                    state[*from] = Visit::Done;
                    order.push(*from);
                    stack.pop();
                    continue;
                };
                *next += 1;
                match state[edge.to] {
                    Visit::Unseen => {
                        state[edge.to] = Visit::Active(stack.len());
                        stack.push((edge.to, 0));
                    }
                    Visit::Active(start) => {
                        // Ἡ τελευταία ἑκάστου ἔξοδος τὸν κύκλον δηλοῖ.
                        let cycle = stack[start..]
                            .iter()
                            .map(|&(v, i)| edges[v][i - 1].claim)
                            .collect();
                        return Err(cycle);
                    }
                    Visit::Done => {}
                }
            }
        }
        order.reverse();
        Ok(Self { edges, order })
    }

    /// Ἐλάχιστοι ὅροι τῶν δοθέντων μὴ ἐλάττους.
    fn propagate(&self, levels: &mut [u32]) -> Option<()> {
        for &from in &self.order {
            for edge in &self.edges[from] {
                levels[edge.to] = levels[edge.to].max(edge.advance(levels[from])?);
            }
        }
        Some(())
    }

    fn longest_trace(&self, outgoing: &[u32], minimum: u32) -> Vec<Claim> {
        let mut trace = Vec::new();
        if minimum == 0 {
            return trace;
        }
        let mut from = outgoing.iter().position(|&d| d == minimum).unwrap();
        while outgoing[from] > 0 {
            let edge = self.edges[from]
                .iter()
                .find(|e| e.advance(outgoing[e.to]) == Some(outgoing[from]))
                .unwrap();
            trace.push(edge.claim);
            from = edge.to;
        }
        trace
    }

    fn paths(&self, prior: usize) -> Vec<AppraisalPath> {
        use AppraisalPath::{LaterToPrior, Neither, PriorToLater};

        let mut paths = vec![Neither; self.edges.len()];
        for &from in &self.order {
            if from == prior || paths[from] == PriorToLater {
                for edge in &self.edges[from] {
                    paths[edge.to] = PriorToLater;
                }
            }
        }
        for &from in self.order.iter().rev() {
            if self.edges[from]
                .iter()
                .any(|edge| edge.to == prior || paths[edge.to] == LaterToPrior)
            {
                paths[from] = LaterToPrior;
            }
        }
        paths
    }
}

#[derive(Debug)]
struct Analysis {
    table: Table,
    graph: Dag,
    incoming: Vec<u32>,
    outgoing: Vec<u32>,
    minimum: u32,
    trace: Vec<Claim>,
}

impl Analysis {
    fn within(&self, reports: u32) -> Result<Histories<'_>, &[Claim]> {
        if reports < self.minimum {
            return Err(&self.trace);
        }
        Ok(Histories {
            analysis: self,
            reports,
        })
    }
}

#[derive(Debug)]
struct Histories<'a> {
    analysis: &'a Analysis,
    reports: u32,
}

impl Histories<'_> {
    fn bounds(&self, node: usize) -> CutRange {
        CutRange {
            first: self.analysis.incoming[node],
            last: self.reports - self.analysis.outgoing[node],
        }
    }

    /// Ἕκαστον καθ᾽ αὑτό, οὐ πάντα ἅμα.
    fn row(&self, prior: u16) -> Option<impl ExactSizeIterator<Item = AppraisalAnswer> + '_> {
        let table = self.analysis.table;
        if prior >= table.priors {
            return None;
        }
        let paths = self.analysis.graph.paths(usize::from(prior));
        let before = self.bounds(usize::from(prior));
        Some((0..table.laters).map(move |later| {
            let node = usize::from(table.priors) + usize::from(later);
            assess_appraisal(before, self.bounds(node), paths[node])
        }))
    }

    /// Τὸ μὲν καθόλου μόνον τοὺς ὅρους στενοῖ· τὸ δὲ κατὰ μέρος καὶ συνάπτει.
    fn witness(&self, requests: &[(Pair, CutRequest)]) -> Result<Option<History>, RequestError> {
        let analysis = self.analysis;
        let mut levels = analysis.incoming.clone();
        let mut upper = Vec::with_capacity(requests.len());
        let mut edges = None;
        for &(pair, request) in requests {
            let (prior, later) = analysis
                .table
                .indices(pair)
                .ok_or(RequestError::Outside(pair))?;
            let limits = appraisal_limits(request, self.reports)
                .ok_or(RequestError::InvalidDates { pair, request })?;
            levels[prior] = levels[prior].max(limits.prior_min);
            upper.push((later, limits.later_max));
            if limits.require_pair {
                let augmented = edges.get_or_insert_with(|| analysis.graph.edges.clone());
                augmented[later].push(Edge {
                    to: prior,
                    claim: (pair, AppraisalFact::Required),
                });
            }
        }
        let augmented = match edges.map(Dag::new).transpose() {
            Ok(graph) => graph,
            Err(_) => return Ok(None),
        };
        let graph = augmented.as_ref().unwrap_or(&analysis.graph);
        if graph.propagate(&mut levels).is_none()
            || levels.iter().any(|&level| level > self.reports)
            || upper
                .into_iter()
                .any(|(later, bound)| levels[later] > bound)
        {
            return Ok(None);
        }
        Ok(Some(History { levels }))
    }
}

#[derive(Debug, PartialEq, Eq)]
enum RequestError {
    Outside(Pair),
    InvalidDates { pair: Pair, request: CutRequest },
}

#[derive(Debug)]
struct History {
    levels: Vec<u32>,
}

impl Table {
    /// Ἄνευ ζητήσεως· ἑκάστου θετικοῦ ὅρου μάρτυς ἢ αἴτημα ἢ ἴση ἀνάγκη.
    fn certifies_least(
        self,
        history: &History,
        reports: u32,
        claims: &[Claim],
        requests: &[(Pair, CutRequest)],
    ) -> bool {
        let levels = &history.levels;
        if levels.len() != usize::from(self.priors) + usize::from(self.laters)
            || levels.iter().any(|&level| level > reports)
        {
            return false;
        }
        let mut supported: Vec<_> = levels.iter().map(|&level| level == 0).collect();
        for &(pair, request) in requests {
            let Some((prior, later)) = self.indices(pair) else {
                return false;
            };
            let Some(limits) = appraisal_limits(request, reports) else {
                return false;
            };
            if limits.prior_min > levels[prior] || levels[later] > limits.later_max {
                return false;
            }
            supported[prior] |= limits.prior_min == levels[prior];
            if limits.require_pair {
                let fact = AppraisalFact::Required;
                if !appraisal_fits(fact, levels[prior], levels[later]) {
                    return false;
                }
                supported[prior] |= appraisal_step(fact, levels[later]) == Some(levels[prior]);
            }
        }
        for &(pair, fact) in claims {
            let Some((prior, later)) = self.indices(pair) else {
                return false;
            };
            if !appraisal_fits(fact, levels[prior], levels[later]) {
                return false;
            }
            let (from, to) = direction(fact, prior, later);
            supported[to] |= appraisal_step(fact, levels[from]) == Some(levels[to]);
        }
        supported.into_iter().all(|yes| yes)
    }
}

#[path = "tests.rs"]
mod tests;
