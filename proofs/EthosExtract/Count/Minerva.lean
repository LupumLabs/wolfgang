import Count.Types
import Ideal.Funs

open Aeneas Aeneas.Std

namespace ethos.minerva

-- Τὰ αὐτὰ τέτταρα μέλη· μόνον τὸ τῶν ὀνομάτων χωρίον διαφέρει.
def metis.gate.Gate.toMinerva {G D P : Type} (gate : metis.gate.Gate G D P) :
    _root_.minerva.metis.gate.Gate G D P where
  coredefaultDefaultInst := gate.coredefaultDefaultInst
  deliverable := gate.deliverable
  advance := gate.advance
  stale := gate.stale

-- minerva/src/metis/ideal/mod.rs:367-375· κενὴ ὑποδοχὴ καὶ ἡ τῆς πύλης ἀρχή.
@[rust_fun
  "minerva::metis::ideal::{core::default::Default<minerva::metis::ideal::Ideal<@T, @G, @Clause0_Dep, @Clause0_Progress>>}::default"]
def metis.ideal.Ideal.Insts.CoreDefaultDefault.default (T : Type) {G D P : Type}
    (gate : metis.gate.Gate G D P) : Result (_root_.minerva.metis.ideal.Ideal T G D P) := do
  let progress ← gate.coredefaultDefaultInst.default
  .ok { progress, pending := alloc.vec.Vec.new (_root_.minerva.metis.event.Event T D) }

-- minerva/src/metis/ideal/mod.rs:155-161· τὸ ἕωλον πίπτει, τὸ δὲ λοιπὸν προστίθεται.
@[rust_fun
  "minerva::metis::ideal::{minerva::metis::ideal::Ideal<@T, @G, @Clause0_Dep, @Clause0_Progress>}::insert"]
def metis.ideal.Ideal.insert {T G D P : Type} (gate : metis.gate.Gate G D P)
    (state : _root_.minerva.metis.ideal.Ideal T G D P)
    (event : _root_.minerva.metis.event.Event T D) :
    Result (_root_.minerva.metis.ideal.Ideal T G D P) := do
  let station ← _root_.minerva.kairos.stamp.Kairos.station_id event.stamp
  let stale ← gate.stale state.progress station event.deps
  if stale then .ok state
  else
    let pending ← alloc.vec.Vec.push state.pending event
    .ok { state with pending }

@[rust_fun
  "minerva::metis::ideal::{minerva::metis::ideal::Ideal<@T, @G, @Clause0_Dep, @Clause0_Progress>}::pop_ready_event"]
def metis.ideal.Ideal.pop_ready_event {T G D P : Type} (gate : metis.gate.Gate G D P)
    (state : _root_.minerva.metis.ideal.Ideal T G D P) :
    Result (Option (_root_.minerva.metis.ideal.released.Released T G D P) ×
      _root_.minerva.metis.ideal.Ideal T G D P) :=
  _root_.minerva.metis.ideal.Ideal.pop_ready_event gate.toMinerva state

-- minerva/src/metis/ideal/released.rs:168-170· μόνον τὸ φανερὸν μέλος.
@[rust_fun
  "minerva::metis::ideal::released::{minerva::metis::ideal::released::Released<@T, @G, @Clause0_Dep, @Clause0_Progress>}::deps"]
def metis.ideal.released.Released.deps {T G D P : Type} (_gate : metis.gate.Gate G D P)
    (witness : _root_.minerva.metis.ideal.released.Released T G D P) : Result D :=
  .ok witness.event.deps

-- minerva/src/metis/ideal/released.rs:162-164· ὁ τοῦ συμβάντος χρόνος.
@[rust_fun
  "minerva::metis::ideal::released::{minerva::metis::ideal::released::Released<@T, @G, @Clause0_Dep, @Clause0_Progress>}::stamp"]
def metis.ideal.released.Released.stamp {T G D P : Type} (_gate : metis.gate.Gate G D P)
    (witness : _root_.minerva.metis.ideal.released.Released T G D P) : Result kairos.stamp.Kairos :=
  .ok witness.event.stamp

-- minerva/src/metis/ideal/mod.rs:253-255· ἡ παροῦσα πρόοδος.
@[rust_fun
  "minerva::metis::ideal::{minerva::metis::ideal::Ideal<@T, @G, @Clause0_Dep, @Clause0_Progress>}::progress"]
def metis.ideal.Ideal.progress {T G D P : Type} (_gate : metis.gate.Gate G D P)
    (state : _root_.minerva.metis.ideal.Ideal T G D P) : Result P :=
  .ok state.progress

end ethos.minerva
