(* sequent.sig

   Gentzen sequent calculi LK (classical) and LJ (intuitionistic) over the
   propositional formula type from the vendored sml-logic library, in pure
   Standard ML, with:

     - a backward PROOF SEARCH that builds derivations (G3cp-style and
       contraction-free for LK; G3ip with a loop check for LJ, pruned by a
       G4ip / Dyckhoff decision procedure);
     - an independent DERIVATION CHECKER that validates every rule application
       and returns the proved end-sequent (so search and checking are two
       separate trusted paths);
     - CUT and a terminating CUT-ELIMINATION procedure transforming a
       derivation with cuts into a cut-free derivation with the same
       end-sequent;
     - cross-validation: for LK, a sequent  |- phi  is provable iff
       `Logic.isTautology phi`.

   A sequent is a pair (antecedent, succedent) of formula lists (multisets):

       Gamma |- Delta        (Gamma the assumptions, Delta the alternatives)

   For LJ the succedent is restricted to at most one formula by the rules
   (the checker enforces it).  The LJ right-disjunction rules are written
   OrR (WeakR (Cut (b, Ax b, d))) for d : G |- a, and
   OrR (WeakR (Cut (a, d, Ax a))) for d : G |- b; the second premise of IffL
   takes the same form.

   A rule reads its principal formula at the head of a zone.  To move a formula
   X of the premise d there, wrap d in WeakL (Cut (X, WeakL (Ax X), d)), or
   WeakR (Cut (X, d, WeakR (Ax X))) on the right.  Like weakening, this is not
   counted as a cut.

   DETERMINISM
   -----------
   No FFI, threads, clock or randomness.  Rule selection in search is in a
   fixed deterministic order; derivations and end-sequents are canonical
   (formula lists sorted by pretty-printed form when returned), so the same
   inputs always produce the same outputs under MLton and Poly/ML.
*)

signature SEQUENT =
sig
  type prop = Logic.prop

  (* a sequent: (antecedent, succedent) *)
  type sequent = prop list * prop list

  datatype system = LK | LJ

  (* derivation trees.  Each node names a rule and carries its premises.
     The leaves are Ax (identity / axiom) and TopR / BotL. *)
  datatype deriv =
      Ax    of prop                              (* A |- A *)
    | TopR                                        (* Gamma |- 1, Delta *)
    | BotL                                        (* Gamma, 0 |- Delta *)
    | NotL  of deriv                              (* from Gamma |- A, Delta *)
    | NotR  of deriv
    | AndL  of deriv
    | AndR  of deriv * deriv
    | OrL   of deriv * deriv
    | OrR   of deriv
    | ImpL  of deriv * deriv
    | ImpR  of deriv
    | IffL  of deriv * deriv
    | IffR  of deriv * deriv
    | WeakL of deriv
    | WeakR of deriv
    | Cut   of prop * deriv * deriv               (* cut formula + two premises *)

  exception Invalid of string

  (* pretty-print a sequent, e.g. "A, B |- C" *)
  val sequentToString : sequent -> string
  val propEq : prop -> prop -> bool

  (* ------------------------------------------------------------------ checker *)
  (* `check sys d` validates the derivation under the chosen system and returns
     the proved end-sequent, or raises Invalid.  For LJ it enforces the
     single-conclusion discipline.  For a derivation from `prove` or `cutElim`
     the result is the sequent asked for.  A hand-built one is read with each
     principal formula at the head of its zone; if that is not possible, the
     result is one of the sequents it proves by picking them elsewhere. *)
  val check : system -> deriv -> sequent

  (* does `d` prove `seq` in `sys`? *)
  val proves : system -> deriv -> sequent -> bool

  (* is the derivation cut-free? *)
  val isCutFree : deriv -> bool

  (* ------------------------------------------------------------------ search *)
  (* backward proof search.  SOME derivation if provable within the (internal,
     formula-size-bounded) search, NONE otherwise. *)
  val prove   : system -> sequent -> deriv option

  (* convenience: is the sequent provable? *)
  val provable : system -> sequent -> bool

  (* prove a single formula as a theorem ( |- phi ) *)
  val proveThm : system -> prop -> deriv option
  val isThm    : system -> prop -> bool

  (* ------------------------------------------------------------------ cut elimination *)
  (* transform a (possibly cut-ful) LK/LJ derivation into a cut-free one with
     the SAME end-sequent.  Raises Invalid if the input does not check. *)
  val cutElim : system -> deriv -> deriv
end
