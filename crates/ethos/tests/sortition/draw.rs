#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct DrawId(pub(super) u64);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct CandidateId(pub(super) usize);

#[derive(Debug, PartialEq, Eq)]
pub(super) enum RosterError {
    Empty,
    NotStrictlyIncreasing {
        previous: CandidateId,
        next: CandidateId,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct DrawSpec<'roster> {
    id: DrawId,
    roster: &'roster [CandidateId],
}

impl<'roster> DrawSpec<'roster> {
    pub(super) fn new(id: DrawId, roster: &'roster [CandidateId]) -> Result<Self, RosterError> {
        if roster.is_empty() {
            return Err(RosterError::Empty);
        }
        for pair in roster.windows(2) {
            let (previous, next) = (pair[0], pair[1]);
            if previous >= next {
                return Err(RosterError::NotStrictlyIncreasing { previous, next });
            }
        }
        Ok(Self { id, roster })
    }

    pub(super) fn transcript(self, bits: &[bool]) -> Transcript<'roster, '_> {
        Transcript::new(self.id, self.roster, bits)
    }
}

#[derive(Clone, Copy)]
pub(super) struct Transcript<'roster, 'bits> {
    id: DrawId,
    roster: &'roster [CandidateId],
    bits: &'bits [bool],
}

impl<'roster, 'bits> Transcript<'roster, 'bits> {
    pub(super) fn new(id: DrawId, roster: &'roster [CandidateId], bits: &'bits [bool]) -> Self {
        Self { id, roster, bits }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum State {
    Pending { width: usize, code: usize },
    Won(usize),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Checkpoint<'roster> {
    draw: DrawSpec<'roster>,
    state: State,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Replay<'roster> {
    pub(super) end: Checkpoint<'roster>,
    pub(super) consumed: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum ScopeError {
    DifferentDraw { expected: DrawId, actual: DrawId },
    DifferentRoster,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum VerificationError {
    Scope(ScopeError),
    UnusedSuffix { consumed: usize },
    StateMismatch { computed: State, claimed: State },
}

impl<'roster> Checkpoint<'roster> {
    pub(super) fn start(draw: DrawSpec<'roster>) -> Self {
        let state = if draw.roster.len() == 1 {
            State::Won(0)
        } else {
            State::Pending { width: 1, code: 0 }
        };
        Self { draw, state }
    }

    pub(super) fn state(self) -> State {
        self.state
    }

    pub(super) fn resume(self, input: Transcript<'_, '_>) -> Result<Replay<'roster>, ScopeError> {
        if input.id != self.draw.id {
            return Err(ScopeError::DifferentDraw {
                expected: self.draw.id,
                actual: input.id,
            });
        }
        if input.roster != self.draw.roster {
            return Err(ScopeError::DifferentRoster);
        }

        let size = self.draw.roster.len();
        let mut state = self.state;
        let mut consumed = 0;
        while let State::Pending { width, code } = state {
            let Some(&bit) = input.bits.get(consumed) else {
                break;
            };
            // code < width < size <= isize::MAX
            let width = width + width;
            let code = code + code + usize::from(bit);
            state = if width < size {
                State::Pending { width, code }
            } else if code < size {
                State::Won(code)
            } else {
                State::Pending {
                    width: width - size,
                    code: code - size,
                }
            };
            consumed += 1;
        }
        Ok(Replay {
            end: Self { state, ..self },
            consumed,
        })
    }

    pub(super) fn verify_exact(
        self,
        input: Transcript<'_, '_>,
        claimed: State,
    ) -> Result<Self, VerificationError> {
        let replay = self.resume(input).map_err(VerificationError::Scope)?;
        if replay.consumed != input.bits.len() {
            return Err(VerificationError::UnusedSuffix {
                consumed: replay.consumed,
            });
        }
        if replay.end.state != claimed {
            return Err(VerificationError::StateMismatch {
                computed: replay.end.state,
                claimed,
            });
        }
        Ok(replay.end)
    }

    pub(super) fn winner(self) -> Option<CandidateId> {
        match self.state {
            State::Pending { .. } => None,
            State::Won(index) => Some(self.draw.roster[index]),
        }
    }
}
