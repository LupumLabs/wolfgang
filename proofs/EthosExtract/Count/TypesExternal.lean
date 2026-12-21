import Aeneas
import Ideal.Types

open Aeneas Aeneas.Std

-- Τὸ περιεχόμενον τοῦ Arc· οὐδεμία περὶ μνήμης ἢ χρόνου ζωῆς ἀπόδειξις.
@[rust_type "alloc::sync::Arc"]
abbrev alloc.sync.Arc (T : Type) := T

-- Ἡ ἰσότης τοῦ ed25519-dalek τὰς 32 ὀκτάδας κρίνει, οὐ τὸ σημεῖον.
@[rust_type "ed25519_dalek::verifying::VerifyingKey"]
abbrev ed25519_dalek.verifying.VerifyingKey := Array Std.U8 32#usize
