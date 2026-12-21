use super::{ListeningAssessment, ListeningGrammar, assess_listening_delay};

use ListeningAssessment::{Bounded, CommonCompletion, Unbounded};

#[derive(Clone, Copy, Debug)]
struct WordGrammar {
    transitions: [[usize; 2]; 2],
    accepting: [bool; 2],
}

impl WordGrammar {
    const fn fixture(self) -> ListeningGrammar {
        ListeningGrammar {
            zero_from_first: self.transitions[0][0] == 1,
            one_from_first: self.transitions[0][1] == 1,
            zero_from_second: self.transitions[1][0] == 1,
            one_from_second: self.transitions[1][1] == 1,
            first_accepts: self.accepting[0],
            second_accepts: self.accepting[1],
        }
    }

    fn accepts_word(self, length: u8, word: u8) -> bool {
        let mut state = 0;
        for index in (0..length).rev() {
            let token = usize::from((word >> index) & 1);
            state = self.transitions[state][token];
        }
        self.accepting[state]
    }

    fn can_finish(self, length: u8, prefix: u8) -> bool {
        self.accepts_word(length, prefix)
            || self.accepts_word(length + 1, prefix << 1)
            || self.accepts_word(length + 1, (prefix << 1) | 1)
    }
}

const fn grammar(transitions: [[usize; 2]; 2], accepting: [bool; 2]) -> WordGrammar {
    WordGrammar {
        transitions,
        accepting,
    }
}

#[test]
fn disjoint_parity_languages_keep_every_unfinished_word_ambiguous() {
    let parity = [[1, 1], [0, 0]];
    let even = grammar(parity, [true, false]);
    let odd = grammar(parity, [false, true]);
    assert_eq!(
        assess_listening_delay(even.fixture(), odd.fixture()),
        Unbounded
    );
}

#[test]
fn a_common_empty_word_takes_precedence_over_ambiguous_prefixes() {
    let parity = [[1, 1], [0, 0]];
    let even = grammar(parity, [true, false]);
    let all = grammar(parity, [true, true]);
    assert_eq!(
        assess_listening_delay(even.fixture(), all.fixture()),
        CommonCompletion,
    );
}

#[test]
fn a_common_complete_word_can_first_arrive_after_three_tokens() {
    let left = grammar([[1, 0], [0, 0]], [false, true]);
    let right = grammar([[1, 0], [0, 1]], [true, false]);
    for length in 0..3 {
        assert!(
            (0..(1 << length)).all(|word| {
                !left.accepts_word(length, word) || !right.accepts_word(length, word)
            })
        );
    }
    assert!(left.accepts_word(3, 0b010) && right.accepts_word(3, 0b010));
    assert_eq!(
        assess_listening_delay(left.fixture(), right.fixture()),
        CommonCompletion,
    );
}

#[test]
fn either_empty_language_gives_bound_zero() {
    let empty = grammar([[1, 1], [0, 0]], [false, false]);
    let nonempty = grammar([[1, 1], [0, 0]], [true, false]);
    assert_eq!(
        assess_listening_delay(empty.fixture(), nonempty.fixture()),
        Bounded(0),
    );
    assert_eq!(
        assess_listening_delay(nonempty.fixture(), empty.fixture()),
        Bounded(0),
    );
}

#[test]
fn the_first_token_can_be_the_exact_finite_bound() {
    let transitions = [[1, 1], [1, 1]];
    let only_empty = grammar(transitions, [true, false]);
    let nonempty_words = grammar(transitions, [false, true]);
    assert!(only_empty.can_finish(0, 0) && nonempty_words.can_finish(0, 0));
    assert!(!only_empty.can_finish(1, 0) && !only_empty.can_finish(1, 1));
    assert_eq!(
        assess_listening_delay(only_empty.fixture(), nonempty_words.fixture()),
        Bounded(1),
    );
    assert_eq!(
        assess_listening_delay(nonempty_words.fixture(), only_empty.fixture()),
        Bounded(1),
    );
}

#[test]
fn finishing_either_reading_can_require_different_next_tokens() {
    let last_token = [[0, 1], [0, 1]];
    let ends_with_zero = grammar(last_token, [true, false]);
    let ends_with_one = grammar(last_token, [false, true]);
    assert!(ends_with_zero.accepts_word(2, 0b10));
    assert!(ends_with_one.accepts_word(2, 0b11));
    assert!(!ends_with_zero.accepts_word(2, 0b11));
    assert!(!ends_with_one.accepts_word(2, 0b10));
    assert_eq!(
        assess_listening_delay(ends_with_zero.fixture(), ends_with_one.fixture()),
        Unbounded,
    );
}

fn word_oracle(left: WordGrammar, right: WordGrammar) -> ListeningAssessment {
    if (0..=3).any(|length| {
        (0..(1 << length))
            .any(|word| left.accepts_word(length, word) && right.accepts_word(length, word))
    }) {
        return CommonCompletion;
    }

    let longest_ambiguous = (0..=4).rev().find(|&length| {
        (0..(1 << length))
            .any(|prefix| left.can_finish(length, prefix) && right.can_finish(length, prefix))
    });
    match longest_ambiguous {
        Some(4) => Unbounded,
        Some(length) => Bounded(length + 1),
        None => Bounded(0),
    }
}

#[test]
fn all_two_state_grammar_pairs_match_the_word_oracle() {
    let grammars: [WordGrammar; 64] = std::array::from_fn(|mask| {
        let transitions = std::array::from_fn(|state| {
            std::array::from_fn(|token| (mask >> (state * 2 + token)) & 1)
        });
        let accepting = std::array::from_fn(|state| mask & (1 << (4 + state)) != 0);
        grammar(transitions, accepting)
    });
    for left in grammars {
        for right in grammars {
            assert_eq!(
                assess_listening_delay(left.fixture(), right.fixture()),
                word_oracle(left, right),
                "{left:?} {right:?}",
            );
        }
    }
}
