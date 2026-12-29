# sml-sequent

[![CI](https://github.com/sjqtentacles/sml-sequent/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-sequent/actions/workflows/ci.yml)

Gentzen **sequent calculi** for propositional logic in pure Standard ML:
**LK** (classical) and **LJ** (intuitionistic), with a backward **proof
search**, an independent **derivation checker**, the **cut** rule, and a
terminating **cut-elimination** procedure. Formulas are the `Logic.prop` type
from [sml-logic](https://github.com/sjqtentacles/sml-logic), so classical
provability can be cross-checked against `Logic.isTautology`.

A sequent is a pair of formula multisets, written `Γ ⊢ Δ` — the antecedent
`Γ` (assumptions) and the succedent `Δ` (alternatives):

```sml
type sequent = prop list * prop list      (* (antecedent, succedent) *)
datatype system = LK | LJ
```

For LJ the succedent is restricted to **at most one** formula; the checker
enforces this.

> **Dependency-light and deterministic.** The only dependency is `sml-logic`
> (for the formula type, pretty-printer, and `isTautology`). No FFI, threads,
> clock, or randomness: rule selection is in a fixed order and every returned
> sequent is canonical (each zone sorted by `Logic.pretty`), so the same inputs
> produce **byte-identical** output under **MLton** and **Poly/ML**.

## Derivations

A `deriv` is a proof tree. Each node names a rule and carries its premises —
it does **not** store the sequent at each node; the end-sequent is
reconstructed by the checker.

```sml
datatype deriv =
    Ax    of prop            (* A ⊢ A          *)
  | TopR                     (* Γ ⊢ 1, Δ        *)
  | BotL                     (* Γ, 0 ⊢ Δ        *)
  | NotL  of deriv  | NotR of deriv
  | AndL  of deriv  | AndR of deriv * deriv
  | OrL   of deriv * deriv   | OrR of deriv
  | ImpL  of deriv * deriv   | ImpR of deriv
  | IffL  of deriv * deriv   | IffR of deriv * deriv
  | WeakL of deriv  | WeakR of deriv
  | Cut   of prop * deriv * deriv    (* cut formula + two premises *)
```

The leaves are `Ax` (identity) and the constants `TopR` / `BotL`. Binary rules
share their ambient context **additively** (no need to guess a context split),
and contraction is absorbed by multiset matching.

## API

```sml
structure Sequent : sig
  type prop = Logic.prop
  type sequent = prop list * prop list
  datatype system = LK | LJ
  datatype deriv = (* … as above … *)
  exception Invalid of string

  val sequentToString : sequent -> string
  val propEq          : prop -> prop -> bool

  (* checker: validate a derivation, return its end-sequent (or raise Invalid) *)
  val check     : system -> deriv -> sequent
  val proves    : system -> deriv -> sequent -> bool
  val isCutFree : deriv -> bool

  (* backward proof search (size-bounded, terminating) *)
  val prove     : system -> sequent -> deriv option
  val provable  : system -> sequent -> bool
  val proveThm  : system -> prop -> deriv option   (* prove  ⊢ φ  *)
  val isThm     : system -> prop -> bool

  (* turn a cut-ful derivation into a cut-free one with the SAME end-sequent *)
  val cutElim   : system -> deriv -> deriv
end
```

`check` and `prove` are **two separate trusted paths**: search builds a
derivation, and the checker independently confirms what it proves. `cutElim`
guarantees the end-sequent is preserved.

## Example

```sml
val P = Logic.Var "p"
val Q = Logic.Var "q"

(* classical theorems *)
val true  = Sequent.isThm Sequent.LK (Logic.parse "p | !p")          (* excluded middle *)
val true  = Sequent.isThm Sequent.LK (Logic.parse "((p -> q) -> p) -> p")  (* Peirce *)
val true  = Sequent.isThm Sequent.LK (Logic.parse "!!p -> p")

(* …but NOT intuitionistically *)
val false = Sequent.isThm Sequent.LJ (Logic.parse "p | !p")
val false = Sequent.isThm Sequent.LJ (Logic.parse "!!p -> p")
val true  = Sequent.isThm Sequent.LJ (Logic.parse "p & q -> p")

(* hand-built derivation, checked independently *)
val seq = Sequent.check Sequent.LK (Sequent.ImpR (Sequent.Ax P))   (* ([], [p -> p]) *)
val "|- p -> p" = Sequent.sequentToString seq

(* cut elimination preserves the end-sequent *)
val cut = Sequent.Cut (P, Sequent.Ax P, Sequent.Ax P)
val endSeq = Sequent.check Sequent.LK cut                 (* ([p], [p]) *)
val cf  = Sequent.cutElim Sequent.LK cut
val true = Sequent.isCutFree cf
val true = Sequent.proves Sequent.LK cf endSeq

(* classical provability agrees with the truth-table decision procedure *)
val phi  = Logic.parse "((p -> q) -> p) -> p"
val true = (Sequent.isThm Sequent.LK phi = Logic.isTautology phi)
```

Running [`examples/demo.sml`](examples/demo.sml) with `make example` prints:

```
=== sml-sequent: Gentzen LK / LJ with cut elimination ===

Classical (LK) theorems
-----------------------
  provable      LK  |- p -> p
  provable      LK  |- p | !p
  provable      LK  |- ((p -> q) -> p) -> p
  provable      LK  |- !!p -> p
  provable      LK  |- !(p & q) -> !p | !q
  provable      LK  |- (p -> q -> r) -> (p -> q) -> p -> r

Intuitionistic (LJ): constructive theorems only
-----------------------------------------------
  provable      LJ  |- p -> p
  provable      LJ  |- p & q -> p
  provable      LJ  |- (p -> q -> r) -> (p -> q) -> p -> r
  not provable  LJ  |- p | !p
  not provable  LJ  |- ((p -> q) -> p) -> p
  not provable  LJ  |- !!p -> p

Independent derivation checking
-------------------------------
  Ax A:  A |- A
  ImpR (Ax A):  |- A -> A
  NotR (Ax A):  |- !A, A
  OrR (NotR (Ax A)):  |- !A | A

Cut elimination preserves the end-sequent
-----------------------------------------
  cut-ful derivation:    p, p -> q, q -> r |- r
      isCutFree = false
  after cutElim:         p, p -> q, q -> r |- r
      isCutFree = true
  end-sequent preserved: true

Cross-validation: LK provability  <->  isTautology
--------------------------------------------------
  agree    isThm=true tautology=true    p -> p
  agree    isThm=true tautology=true    p | !p
  agree    isThm=true tautology=true    p & q -> p
  agree    isThm=false tautology=false    p -> q
  agree    isThm=true tautology=true    (p <-> q) -> (q <-> p)
  agree    isThm=true tautology=true    ((p -> q) -> p) -> p
  agree    isThm=false tautology=false    p & !p
```

## How it works

**Two checking paths.** Because a `deriv` stores no sequents, the end-sequent
is reconstructed from the leaves:

- a **positional** checker backs `check` — each rule's principal formula sits
  at the head of the relevant zone, and reconstruction is total and correct for
  the head-normal derivations you build by hand, and for every derivation that
  `prove` or `cutElim` returns, so `check` gives back exactly the goal;
- a **goal-directed** checker backs `proves`: given a *target* sequent it verifies top-down, placing the
  principal anywhere in its zone and matching contexts as **multisets** up to
  connective commutativity. This tolerates derivations that are not
  head-normal.

**Termination.** LK search uses a contraction-free, G3cp-style calculus and a
formula-size bound. LJ search uses G3ip, where a hypothesis can be used more
than once, with a loop check on the current branch; a G4ip (Dyckhoff) decision
procedure prunes subgoals that have no proof. `cutElim` recurses on cut rank / degree and always
returns a cut-free derivation.

**Structural rules.** `WeakL` / `WeakR` carry no formula in the datatype, so an
added formula `X` is recorded with a small `Cut`-with-`Ax` encoding that the
checker, `isCutFree`, and `cutElim` all recognise as admissible weakening.
In LJ, `OrR` over a premise weakened this way is the rule that proves `a | b`
from a proof of just `a` or just `b` (likewise the second premise of `IffL`).
Exchange has a similar encoding, `WeakL (Cut (X, WeakL (Ax X), d))` on the left
and `WeakR (Cut (X, d, WeakR (Ax X)))` on the right, which moves `X` to the head
of its zone, where the next rule reads it. `prove` inserts it where needed.

## Build & test

Requires [MLton](http://mlton.org/) and/or [Poly/ML](https://polyml.org/).

```sh
make test        # build + run the suite under MLton
make test-poly   # run the suite under Poly/ML
make all-tests   # both
make example     # build + run the demo
make clean
```

## Installing with smlpkg

```sh
smlpkg add github.com/sjqtentacles/sml-sequent
smlpkg sync
```

Reference `lib/github.com/sjqtentacles/sml-sequent/sequent.mlb` from your own
`.mlb` (MLton / MLKit), or feed `sources.mlb` to `tools/polybuild` (Poly/ML).
The dependency on `sml-logic` is wired through `sml.pkg`.

## Layout

```
sml.pkg                                   smlpkg manifest (requires sml-logic)
Makefile                                  MLton + Poly/ML targets
.github/workflows/ci.yml                  CI: MLton + Poly/ML
lib/github.com/sjqtentacles/sml-sequent/
  sequent.sig    SEQUENT signature
  sequent.sml    checker + search + cut elimination
  sequent.mlb / sources.mlb
examples/
  demo.sml       LK/LJ theorems, checking, cut elimination, cross-validation
  main.sml / sources.mlb
test/
  harness.sml / test.sml                  210 reference checks
  entry.sml / main.sml
tools/polybuild                           Poly/ML build wrapper
```

## Tests

210 deterministic checks covering: `sequentToString` / `propEq`; the checker on
axioms, constants, and unary/binary rules; rejection of malformed derivations;
LK proof search on classical tautologies (`p | !p`, Peirce's law, double-
negation elimination, De Morgan, the **S** combinator) with an
`isThm ⇔ isTautology` corpus cross-check against `sml-logic`; LJ search
confirming the constructively *valid* theorems while **rejecting** classically-
only ones; that every `prove` output independently `check`s to its goal and is
cut-free; `isCutFree`; and `cutElim` — including a cut chain — verified to
produce a cut-free derivation with the **same** end-sequent. Run
`make all-tests` to confirm identical output under both compilers.

## License

MIT. See [LICENSE](LICENSE).
