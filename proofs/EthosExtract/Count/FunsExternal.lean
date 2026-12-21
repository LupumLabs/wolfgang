import Count.Minerva

open Aeneas Aeneas.Std

@[rust_fun
  "ed25519_dalek::verifying::{core::cmp::PartialEq<ed25519_dalek::verifying::VerifyingKey, ed25519_dalek::verifying::VerifyingKey>}::eq"]
def ed25519_dalek.verifying.VerifyingKey.Insts.CoreCmpPartialEqVerifyingKey.eq
    (left right : ed25519_dalek.verifying.VerifyingKey) : Result Bool :=
  .ok (left == right)

-- Ἕκαστον ἑαυτῷ ἴσον· ἡ κοινὴ θέσις οὐ μεταβάλλει τὴν κρίσιν.
@[rust_fun
  "alloc::sync::{core::cmp::PartialEq<alloc::sync::Arc<@T>, alloc::sync::Arc<@T>>}::eq"]
def alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq
    {T : Type} (_A : Type) (comparison : core.cmp.PartialEq T T)
    (left right : alloc.sync.Arc T) : Result Bool :=
  comparison.eq left right

@[rust_fun "core::tuple::{core::cmp::PartialEq<(@U, @T), (@U, @T)>}::eq"]
def ethos.Pair.Insts.CoreCmpPartialEqPair.eq
    {U T : Type} (first : core.cmp.PartialEq U U) (second : core.cmp.PartialEq T T)
    (left right : U × T) : Result Bool := do
  let same ← first.eq left.1 right.1
  if same then second.eq left.2 right.2 else .ok false

-- Τὸ αὐτὸ περιεχόμενον· ὁ ἀριθμὸς τῶν κοινωνούντων καὶ ἡ ἀποτυχία οὐ μετροῦνται.
@[rust_fun "alloc::sync::{core::clone::Clone<alloc::sync::Arc<@T>>}::clone"]
def alloc.sync.Arc.Insts.CoreCloneClone.clone
    {T A : Type} (_allocator : core.clone.Clone A) (value : alloc.sync.Arc T) :
    Result (alloc.sync.Arc T) :=
  .ok value

@[rust_fun "alloc::sync::{core::ops::deref::Deref<alloc::sync::Arc<@T>, @T>}::deref"]
def alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref
    {T : Type} (_A : Type) (value : alloc.sync.Arc T) : Result T :=
  .ok value

@[rust_fun
  "alloc::vec::{core::iter::traits::collect::IntoIterator<&'a alloc::vec::Vec<@T>, &'a @T, core::slice::iter::Iter<'a, @T>>}::into_iter"]
def ethos.SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
    {T : Type} (_A : Type) (value : alloc.vec.Vec T) : Result (core.slice.iter.Iter T) :=
  core.slice.Slice.iter (alloc.vec.Vec.deref value)

@[rust_fun "alloc::vec::{core::default::Default<alloc::vec::Vec<@T>>}::default"]
def alloc.vec.Vec.Insts.CoreDefaultDefault.default (T : Type) : Result (alloc.vec.Vec T) :=
  .ok (alloc.vec.Vec.new T)
