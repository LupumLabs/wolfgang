import Count.Types

namespace ethos.«ἦθος».«κοινωνία».«πεπραγμένον».«βεβαίωσις»

/-- An uninterpreted witness label. No deed operation or encoding is modeled. -/
structure «ΒεβαιωμένονΠεπραγμένον» where
  label : Nat

end ethos.«ἦθος».«κοινωνία».«πεπραγμένον».«βεβαίωσις»

namespace ethos.«ἦθος»

/-- Uninspected context, evidence containers and response grounds.
    Labels model neither validation, evidence contents, nor source identity. -/
structure «περί».«πρᾶγμα».«Περί» where
  label : Nat

structure «κοινωνία».«χάριτες».«Χάριτες» where
  label : Nat

structure «ἐπικύρωσις».«ἐκκλησία».«ἄφεσις».«ἈφεθεῖσαΠρότασις» where
  label : Nat

structure «νουθέτησις».«λόγος».«Λόγος» where
  label : Nat

end ethos.«ἦθος»
