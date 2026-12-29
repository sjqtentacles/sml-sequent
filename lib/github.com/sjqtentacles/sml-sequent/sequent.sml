(* sequent.sml

   Gentzen sequent calculi LK (classical) and LJ (intuitionistic) over the
   propositional formula type from the vendored sml-logic library.

   ============================================================================
   HOW DERIVATIONS ARE REPRESENTED, CHECKED, AND SEARCHED
   ============================================================================

   The `deriv` datatype stores ONLY the rule name and its premises, never the
   sequents at each node.  An end-sequent is therefore RECONSTRUCTED from the
   leaves.  There are two reconstruction / validation paths:

   (1) POSITIONAL checker `chk` (used by the public `check`).  Each rule's
       principal (decomposed) formula sits at the HEAD of the relevant zone of
       its premise(s), and the conclusion places the introduced formula at the
       head of its zone:

         Ax A          : A |- A
         TopR          : |- 1
         BotL          : 0 |-
         NotR d        : premise (a::G, D)            => (G, ~a :: D)
         NotL d        : premise (G, a::D)            => (~a :: G, D)
         AndL d        : premise (a::b::G, D)         => (a&b :: G, D)
         AndR(d1,d2)   : p1 (G, a::D), p2 (G, b::D)   => (G, a&b :: D)
         OrR d         : premise (G, a::b::D)         => (G, a|b :: D)
         OrL(d1,d2)    : p1 (a::G, D), p2 (b::G, D)   => (a|b :: G, D)
         ImpR d        : premise (a::G, b::D)         => (G, a->b :: D)
         ImpL(d1,d2)   : p1 (G, a::D), p2 (b::G, D)   => (a->b :: G, D)
         IffR(d1,d2)   : ...                          => (G, a<->b :: D)
         IffL(d1,d2)   : ...                          => (a<->b :: G, D)
         Cut(A,d1,d2)  : p1 (G, A::D), p2 (A::G, D)   => (G, D)

       This reconstruction is total and correct for HEAD-NORMAL derivations
       (every hand-built derivation here, and the documented convention).

   (2) GOAL-DIRECTED checker `recon` (used by `proves`, hence by `prove` to
       verify its own output, and by `cutElim`).  Given a TARGET sequent it
       checks top-down whether the derivation reconstructs it, choosing the
       principal anywhere in the relevant zone and comparing contexts as
       MULTISETS up to connective commutativity (`canonProp`).  This tolerates
       proofs that are not head-normal.

   ADDITIVE binary rules.  Binary rules SHARE their ambient context additively
   (`mergeZ` collapses duplicates), so contraction is absorbed and search need
   not guess context splits.

   STRUCTURAL rules.  WeakL / WeakR carry no formula in the datatype, so an
   added formula X is recorded by the encoding
         weakLhead (X, d) = WeakL (Cut (X, Ax X, d))   (* prepend X, antecedent *)
         weakRhead (X, d) = WeakR (Cut (X, d, Ax X))   (* prepend X, succedent  *)
   (and `*tail` variants that append).  `chk`, `isCutFree`, `cutElim`, and
   `recon` all recognise this encoding and treat it as admissible weakening.
   Exchange has an encoding of the same kind, which moves a formula X that the
   premise already has to the head of its zone:
         exchL (X, d) = WeakL (Cut (X, WeakL (Ax X), d))
         exchR (X, d) = WeakR (Cut (X, d, WeakR (Ax X)))
   `prove` uses it to put each principal formula where `chk` reads it, so the
   positional reading of its output is the goal, formula for formula.

   Contexts are matched as MULTISETS (order-insensitive, multiplicity-sensitive)
   via Logic.pretty-sorted comparison.  Every sequent returned by `check` /
   `prove` is CANONICAL: each zone sorted by Logic.pretty, so output is
   byte-identical under MLton and Poly/ML.

   For LJ the single-conclusion discipline is enforced: every node of the
   derivation must have at most one succedent formula.  The two premises that
   classically read  G |- a, b  (that of OrR, the second one of IffL) are written
   in LJ as a right-weakening of a proof of  G |- a  or of  G |- b,  e.g.
         OrR (weakRtail (b, d))     from d : G |- a   conclude  G |- a|b
         OrR (weakRhead (a, d))     from d : G |- b   conclude  G |- a|b
   and only the proof under the weakening has to keep to one formula.  NotL,
   ImpL and IffL may keep their principal formula in the premise G |- a; the
   conclusion then has it once.
*)

structure Sequent :> SEQUENT =
struct
  structure L = Logic

  type prop = L.prop
  type sequent = prop list * prop list

  datatype system = LK | LJ

  datatype deriv =
      Ax    of prop
    | TopR
    | BotL
    | NotL  of deriv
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
    | Cut   of prop * deriv * deriv

  exception Invalid of string

  (* ------------------------------------------------------------------ props *)

  (* structural: two different formulas can print alike, e.g. the atom named
     "0" and the constant FalseP *)
  fun propEq (a : prop) b = (a = b)
  fun pcmp (a, b) = String.compare (L.pretty a, L.pretty b)
  fun ple (a, b) = (case pcmp (a, b) of GREATER => false | _ => true)

  (* canonicalise a formula by sorting the operands of the COMMUTATIVE
     connectives (And/Or/Iff) into pretty order.  Used only when COMPARING a
     proved formula to a goal: `prove` may build a syntactically reordered but
     logically identical connective (e.g. `~p | p` for the goal `p | ~p`),
     and this collapses that difference.  Implication is NOT commutative and is
     left untouched. *)
  fun canonProp p =
    case p of
        L.Not a => L.Not (canonProp a)
      | L.Imp (a, b) => L.Imp (canonProp a, canonProp b)
      | L.And (a, b) =>
          let val (a, b) = (canonProp a, canonProp b)
          in if ple (a, b) then L.And (a, b) else L.And (b, a) end
      | L.Or (a, b) =>
          let val (a, b) = (canonProp a, canonProp b)
          in if ple (a, b) then L.Or (a, b) else L.Or (b, a) end
      | L.Iff (a, b) =>
          let val (a, b) = (canonProp a, canonProp b)
          in if ple (a, b) then L.Iff (a, b) else L.Iff (b, a) end
      | other => other

  (* stable insertion sort by pretty form (deterministic on both compilers) *)
  fun sortZ xs =
    let fun ins (x, []) = [x]
          | ins (x, y::ys) = if ple (x, y) then x :: y :: ys else y :: ins (x, ys)
    in List.foldr ins [] xs end

  fun canon (g, d) = (sortZ g, sortZ d) : sequent

  (* remove ONE occurrence of a from xs; NONE if absent *)
  fun removeOne (a, xs) =
    let fun go [] = NONE
          | go (y::ys) =
              if propEq a y then SOME ys
              else (case go ys of NONE => NONE | SOME zs => SOME (y :: zs))
    in go xs end

  fun mem (a, xs) = List.exists (fn y => propEq a y) xs

  (* Recover the real base sub-derivation of an encoded weakening node.
     A WeakL/WeakR wraps  Cut(X, l, r)  where exactly one of l,r is the marker
     `Ax X` and the other is the genuine base proof.  These helpers return SOME
     base for a recognised encoding and NONE otherwise (a structural no-op). *)
  fun weakBase (x, l, r) =
    case r of
        Ax xr => if propEq x xr then SOME l
                 else (case l of Ax xl => if propEq x xl then SOME r else NONE | _ => NONE)
      | _ => (case l of Ax xl => if propEq x xl then SOME r else NONE | _ => NONE)

  (* LJ has no two-formula succedents, so a premise that must read  G |- a, b
     (that of OrR, the second one of IffL) is written there as a right-weakening
     of  G |- a  or  G |- b.  SOME (added formula, base proof) for that shape. *)
  fun rightWeakened (WeakR (Cut (x, l, r))) =
        Option.map (fn base => (x, base)) (weakBase (x, l, r))
    | rightWeakened _ = NONE

  (* conclude with the principal formula x on the left of zone g.  An LJ left
     rule may keep x in its left premise (G3ip), in which case the conclusion
     contracts the two copies. *)
  fun principalL sys (x, g) =
    case (sys, removeOne (x, g)) of
        (LJ, SOME g') => x :: g'
      | _ => x :: g

  (* rebuild a recognised weakening encoding, swapping in a new base proof while
     keeping the head/tail orientation. *)
  fun encodeWeakL (x, l, r, newBase) =
    (case r of
         Ax xr => if propEq x xr then Cut (x, newBase, r)         (* tail form: base on left *)
                  else (case l of Ax _ => Cut (x, l, newBase) | _ => Cut (x, l, r))
       | _ => (case l of Ax _ => Cut (x, l, newBase) | _ => Cut (x, l, r)))
  fun encodeWeakR (x, l, r, newBase) =
    (case l of
         Ax xl => if propEq x xl then Cut (x, l, newBase)         (* tail form: base on right *)
                  else (case r of Ax _ => Cut (x, newBase, r) | _ => Cut (x, l, r))
       | _ => (case r of Ax _ => Cut (x, newBase, r) | _ => Cut (x, l, r)))

  (* the encoded exchanges: x moves to the head of its zone.  When d is `Ax x`
     the shape reads as a weakening, but then there is nothing to move. *)
  fun exchL (x, d) = WeakL (Cut (x, WeakL (Ax x), d))
  fun exchR (x, d) = WeakR (Cut (x, d, WeakR (Ax x)))

  fun isAx (x, Ax y) = propEq x y
    | isAx _ = false

  (* recognise them, given the premise of the WeakL / WeakR node *)
  fun exchangedL (Cut (x, WeakL m, d)) =
        if isAx (x, m) andalso not (isAx (x, d)) then SOME (x, d) else NONE
    | exchangedL _ = NONE
  fun exchangedR (Cut (x, d, WeakR m)) =
        if isAx (x, m) andalso not (isAx (x, d)) then SOME (x, d) else NONE
    | exchangedR _ = NONE

  (* remove the LAST occurrence of x: an exchange takes that one, so that a
     second exchange of an equal formula does not pick up the first again *)
  fun removeLast (x, xs) = Option.map List.rev (removeOne (x, List.rev xs))

  fun toHead (x, zone) =
    case removeLast (x, zone) of
        SOME rest => x :: rest
      | NONE => raise Invalid "exchange: formula is not in the premise"

  (* d reads its zone as `from`; add the exchanges (`exch`) that make it read
     `to`, a permutation of it *)
  fun arrange exch (from, to) d =
    let
      fun go (moved, to, from) =
        if to = from then List.foldl exch d moved
        else case to of
                 [] => d
               | x :: to' =>
                   (case removeLast (x, from) of
                        SOME from' => go (x :: moved, to', from')
                      | NONE => d)
    in go ([], to, from) end

  (* multiset union that collapses duplicate formulas (set-union per formula).
     This is what makes the binary rules ADDITIVE / contraction-absorbing: a
     formula shared by both premise contexts contributes a single copy to the
     conclusion, so contraction never needs an explicit rule. *)
  fun mergeZ (xs, ys) =
    List.foldr (fn (y, acc) => if mem (y, acc) then acc else y :: acc) xs ys

  (* ------------------------------------------------------------------ printing *)

  fun sequentToString (g, d) =
    let val (g, d) = canon (g, d)
        fun zs xs = String.concatWith ", " (map L.pretty xs)
        val ls = zs g and rs = zs d
    in
      if ls = "" andalso rs = "" then "|-"
      else if ls = "" then "|- " ^ rs
      else if rs = "" then ls ^ " |-"
      else ls ^ " |- " ^ rs
    end

  (* ------------------------------------------------------------------ checker *)

  fun fail msg = raise Invalid msg

  (* compute the RAW (un-canonicalised) end-sequent of d, validating each rule. *)
  fun chk sys d : sequent =
    case d of
        Ax a => ([a], [a])
      | TopR => ([], [L.TrueP])
      | BotL => ([L.FalseP], [])
      | NotR d1 =>
          (case chk sys d1 of
              (a :: g, dd) => (g, L.Not a :: dd)
            | _ => fail "NotR: premise antecedent is empty")
      | NotL d1 =>
          (case chk sys d1 of
              (g, a :: dd) => (principalL sys (L.Not a, g), dd)
            | _ => fail "NotL: premise succedent is empty")
      | AndL d1 =>
          (case chk sys d1 of
              (a :: b :: g, dd) => (L.And (a, b) :: g, dd)
            | _ => fail "AndL: premise needs two antecedent formulas")
      | AndR (d1, d2) =>
          (case (chk sys d1, chk sys d2) of
              ((g1, a :: dd1), (g2, b :: dd2)) =>
                (mergeZ (g1, g2), L.And (a, b) :: mergeZ (dd1, dd2))
            | _ => fail "AndR: each premise needs a succedent formula")
      | OrR d1 =>
          (case chk sys d1 of
              (g, a :: b :: dd) => (g, L.Or (a, b) :: dd)
            | _ => fail "OrR: premise needs two succedent formulas")
      | OrL (d1, d2) =>
          (case (chk sys d1, chk sys d2) of
              ((a :: g1, dd1), (b :: g2, dd2)) =>
                (L.Or (a, b) :: mergeZ (g1, g2), mergeZ (dd1, dd2))
            | _ => fail "OrL: each premise needs an antecedent formula")
      | ImpR d1 =>
          (case chk sys d1 of
              (a :: g, b :: dd) => (g, L.Imp (a, b) :: dd)
            | _ => fail "ImpR: premise needs antecedent and succedent heads")
      | ImpL (d1, d2) =>
          (case (chk sys d1, chk sys d2) of
              ((g1, a :: dd1), (b :: g2, dd2)) =>
                (principalL sys (L.Imp (a, b), mergeZ (g1, g2)), mergeZ (dd1, dd2))
            | _ => fail "ImpL: premise shapes wrong")
      | IffR (d1, d2) =>
          (case (chk sys d1, chk sys d2) of
              ((a :: g1, b :: dd1), (b' :: g2, a' :: dd2)) =>
                if propEq a a' andalso propEq b b'
                then (mergeZ (g1, g2), L.Iff (a, b) :: mergeZ (dd1, dd2))
                else fail "IffR: premise formulas do not align"
            | _ => fail "IffR: premise shapes wrong")
      | IffL (d1, d2) =>
          (case (chk sys d1, chk sys d2) of
              ((a :: b :: g1, dd1), (g2, a' :: b' :: dd2)) =>
                if propEq a a' andalso propEq b b'
                then (principalL sys (L.Iff (a, b),
                                      case sys of LK => mergeZ (g1, g2)
                                                | LJ => mergeZ (g2, g1)),
                      mergeZ (dd1, dd2))
                else fail "IffL: premise formulas do not align"
            | _ => fail "IffL: premise shapes wrong")
      | WeakL d1 =>
          (* Functional left-weakening.  Because the constructor carries no
             formula, search emits the encoded shape
                 WeakL (Cut (X, Ax X, base))
             where X is the weakened formula and `base` the real subproof; the
             `Ax X` marker makes X recoverable.  This is admissible weakening, so
             it is sound to accept.  An encoded exchange moves X to the head.
             Any other WeakL shape is a structural no-op. *)
          (case exchangedL d1 of
              SOME (x, base) =>
                let val (g, dd) = chk sys base in (toHead (x, g), dd) end
            | NONE =>
           case d1 of
              Cut (x, l, r) =>
                (case (l, r) of
                    (_, Ax xr) =>
                      if propEq x xr
                      then let val (g, dd) = chk sys l in (g @ [x], dd) end
                      else (case l of
                              Ax xl => if propEq x xl
                                       then let val (g, dd) = chk sys r in (x :: g, dd) end
                                       else chk sys d1
                            | _ => chk sys d1)
                  | (Ax xl, _) =>
                      if propEq x xl
                      then let val (g, dd) = chk sys r in (x :: g, dd) end
                      else chk sys d1
                  | _ => chk sys d1)
            | _ => chk sys d1)
      | WeakR d1 =>
          (* Functional right-weakening.  Two encodings:
               WeakR (Cut (X, base, Ax X))  -> prepend X to the succedent
               WeakR (Cut (X, Ax X, base))  -> append  X to the succedent
             and the encoded exchange, as for WeakL. *)
          (case exchangedR d1 of
              SOME (x, base) =>
                let val (g, dd) = chk sys base in (g, toHead (x, dd)) end
            | NONE =>
           case d1 of
              Cut (x, l, r) =>
                (case (l, r) of
                    (Ax xl, _) =>
                      if propEq x xl
                      then let val (g, dd) = chk sys r in (g, dd @ [x]) end
                      else (case r of
                              Ax xr => if propEq x xr
                                       then let val (g, dd) = chk sys l in (g, x :: dd) end
                                       else chk sys d1
                            | _ => chk sys d1)
                  | (_, Ax xr) =>
                      if propEq x xr
                      then let val (g, dd) = chk sys l in (g, x :: dd) end
                      else chk sys d1
                  | _ => chk sys d1)
            | _ => chk sys d1)
      | Cut (a, d1, d2) =>
          let val (g1, dd1) = chk sys d1
              val (g2, dd2) = chk sys d2
          in
            case removeOne (a, dd1) of
                NONE => fail "Cut: cut formula not in left premise succedent"
              | SOME dd1' =>
                (case removeOne (a, g2) of
                    NONE => fail "Cut: cut formula not in right premise antecedent"
                  | SOME g2' => (mergeZ (g1, g2'), mergeZ (dd1', dd2)))
          end

  (* ---- tolerant multi-reading checker -----------------------------------
     `chk` above fixes the principal formula at the HEAD of each premise zone.
     A proof produced by search may, after reconstruction, present the principal
     at a different position (e.g. an inner left-rule prepends to the antecedent,
     displacing an atom an outer right-rule needs).  `chkAll` therefore returns
     EVERY end-sequent the derivation can validly reconstruct, choosing the
     principal nondeterministically from anywhere in the relevant zone.  A
     derivation is then taken to prove a goal iff some reading matches it (up to
     multiset/commutativity), which is exactly soundness for these structural
     rules.  Derivations in practice are small, so the branching is cheap. *)
  fun picks xs =
    (* all ways to pick one element x from xs, returning (x, rest) *)
    let fun go (_, []) = []
          | go (acc, y :: ys) = (y, List.revAppend (acc, ys)) :: go (y :: acc, ys)
    in go ([], xs) end

  fun pairs2 xs =
    (* all ways to pick an ORDERED pair of distinct positions (x, y, rest) *)
    List.concat (map (fn (x, rest) => map (fn (y, rest2) => (x, y, rest2)) (picks rest)) (picks xs))

  (* conclusions of a left rule: principal added, and (G3ip) contracted *)
  fun principalsL (x, g) =
    case removeOne (x, g) of NONE => [x :: g] | SOME g' => [x :: g, x :: g']

  fun sameBag ([], []) = true
    | sameBag (x :: xs, ys) =
        (case removeOne (x, ys) of NONE => false | SOME ys' => sameBag (xs, ys'))
    | sameBag _ = false

  (* keep the first of the readings that are equal as multisets: every rule
     picks its principal from anywhere, so the others add nothing but work *)
  fun distinct (readings : sequent list) =
    List.rev (List.foldl (fn ((g, dd), acc) =>
        if List.exists (fn (g', dd') => sameBag (g, g') andalso sameBag (dd, dd')) acc
        then acc else (g, dd) :: acc) [] readings)

  (* for LJ only the readings that keep at most one succedent formula at every
     node, apart from the G |- a, b premises (`pairAll`) *)
  fun chkAll sys d : sequent list =
    List.filter (fn (_, dd) => sys = LK orelse List.length dd <= 1)
    (distinct (case d of
        Ax a => [([a], [a])]
      | TopR => [([], [L.TrueP])]
      | BotL => [([L.FalseP], [])]
      | NotR d1 =>
          List.concat (map (fn (g, dd) =>
              map (fn (a, g') => (g', L.Not a :: dd)) (picks g)) (chkAll sys d1))
      | NotL d1 =>
          List.concat (map (fn (g, dd) =>
              List.concat (map (fn (a, dd') =>
                  map (fn g' => (g', dd')) (principalsL (L.Not a, g))) (picks dd))) (chkAll sys d1))
      | AndL d1 =>
          List.concat (map (fn (g, dd) =>
              map (fn (a, b, g') => (L.And (a, b) :: g', dd)) (pairs2 g)) (chkAll sys d1))
      | OrR d1 =>
          List.concat (map (fn (g, dd) =>
              map (fn (a, b, dd') => (g, L.Or (a, b) :: dd')) (pairs2 dd)) (pairAll sys d1))
      | ImpR d1 =>
          List.concat (map (fn (g, dd) =>
              List.concat (map (fn (a, g') =>
                  map (fn (b, dd') => (g', L.Imp (a, b) :: dd')) (picks dd)) (picks g))) (chkAll sys d1))
      | AndR (d1, d2) =>
          List.concat (map (fn (g1, dd1) =>
            List.concat (map (fn (g2, dd2) =>
              List.concat (map (fn (a, dd1') =>
                map (fn (b, dd2') => (mergeZ (g1, g2), L.And (a, b) :: mergeZ (dd1', dd2'))) (picks dd2))
                (picks dd1))) (chkAll sys d2))) (chkAll sys d1))
      | OrL (d1, d2) =>
          List.concat (map (fn (g1, dd1) =>
            List.concat (map (fn (g2, dd2) =>
              List.concat (map (fn (a, g1') =>
                map (fn (b, g2') => (L.Or (a, b) :: mergeZ (g1', g2'), mergeZ (dd1, dd2))) (picks g2))
                (picks g1))) (chkAll sys d2))) (chkAll sys d1))
      | ImpL (d1, d2) =>
          List.concat (map (fn (g1, dd1) =>
            List.concat (map (fn (g2, dd2) =>
              List.concat (map (fn (a, dd1') =>
                List.concat (map (fn (b, g2') =>
                    map (fn g' => (g', mergeZ (dd1', dd2)))
                        (principalsL (L.Imp (a, b), mergeZ (g1, g2')))) (picks g2)))
                (picks dd1))) (chkAll sys d2))) (chkAll sys d1))
      | IffR (d1, d2) =>
          List.concat (map (fn (g1, dd1) =>
            List.concat (map (fn (g2, dd2) =>
              List.concat (map (fn (a, g1') =>
                List.concat (map (fn (b, dd1') =>
                  List.concat (map (fn (b2, g2') =>
                    map (fn (a2, dd2') =>
                          (mergeZ (g1', g2'), L.Iff (a, b) :: mergeZ (dd1', dd2')))
                        (List.filter (fn (x, _) => propEq x a) (picks dd2)))
                    (List.filter (fn (x, _) => propEq x b) (picks g2))))
                  (picks dd1)))
                (picks g1))) (chkAll sys d2))) (chkAll sys d1))
      | IffL (d1, d2) =>
          List.concat (map (fn (g1, dd1) =>
            List.concat (map (fn (g2, dd2) =>
              List.concat (map (fn (a, b, g1') =>
                  List.concat (map (fn (a2, dd2') =>
                    List.concat (map (fn (b2, dd2'') =>
                          (L.Iff (a, b) :: mergeZ (g1', g2), mergeZ (dd1, dd2''))
                          :: (if mem (L.Iff (a, b), g2)           (* kept in g2 *)
                              then [(mergeZ (g2, g1'), mergeZ (dd1, dd2''))] else []))
                        (List.filter (fn (x, _) => propEq x b) (picks dd2'))))
                    (List.filter (fn (x, _) => propEq x a) (picks dd2))))
                (pairs2 g1))) (pairAll sys d2))) (chkAll sys d1))
      | WeakL d1 =>
          (case exchangedL d1 of
              SOME (x, base) => List.filter (fn (g, dd) => mem (x, g)) (chkAll sys base)
            | NONE =>
           case d1 of
              Cut (x, l, r) =>
                (case weakBase (x, l, r) of
                     SOME base => List.concat (map (fn (g, dd) => [(x :: g, dd), (g @ [x], dd)]) (chkAll sys base))
                   | NONE => chkAll sys d1)
            | _ => chkAll sys d1)
      | WeakR d1 =>
          (case exchangedR d1 of
              SOME (x, base) => List.filter (fn (g, dd) => mem (x, dd)) (chkAll sys base)
            | NONE =>
           case d1 of
              Cut (x, l, r) =>
                (case weakBase (x, l, r) of
                     SOME base => List.concat (map (fn (g, dd) => [(g, x :: dd), (g, dd @ [x])]) (chkAll sys base))
                   | NONE => chkAll sys d1)
            | _ => chkAll sys d1)
      | Cut (a, d1, d2) =>
          List.concat (map (fn (g1, dd1) =>
            List.concat (map (fn (g2, dd2) =>
              case (removeOne (a, dd1), removeOne (a, g2)) of
                  (SOME dd1', SOME g2') => [(mergeZ (g1, g2'), mergeZ (dd1', dd2))]
                | _ => []) (chkAll sys d2))) (chkAll sys d1))))

  and pairAll LK d = chkAll LK d
    | pairAll LJ d =
        (case rightWeakened d of
             SOME (x, base) => map (fn (g, dd) => (g, x :: dd)) (chkAll LJ base)
           | NONE => [])

  fun checkSystem (sys, (g, d) : sequent) =
    case sys of
        LK => ()
      | LJ => if List.length d <= 1 then ()
              else fail "LJ: succedent has more than one formula"

  (* validate LJ discipline at every node *)
  fun chkLJ d : sequent =
    let val seq = chk LJ d
        val () = checkSystem (LJ, seq)
        (* the G |- a, b premises, which LJ writes as a weakening *)
        fun chkPair d1 =
          case rightWeakened d1 of
              SOME (_, base) => ignore (chkLJ base)
            | NONE => ignore (chkLJ d1)
        (* also recurse to check premises obey single-conclusion *)
        val () =
          case d of
              NotL d1 => ignore (chkLJ d1)
            | NotR d1 => ignore (chkLJ d1)
            | AndL d1 => ignore (chkLJ d1)
            | OrR  d1 => chkPair d1
            | ImpR d1 => ignore (chkLJ d1)
            | AndR (d1, d2) => (ignore (chkLJ d1); ignore (chkLJ d2))
            | OrL  (d1, d2) => (ignore (chkLJ d1); ignore (chkLJ d2))
            | ImpL (d1, d2) => (ignore (chkLJ d1); ignore (chkLJ d2))
            | IffR (d1, d2) => (ignore (chkLJ d1); ignore (chkLJ d2))
            | IffL (d1, d2) => (ignore (chkLJ d1); chkPair d2)
            | WeakL d1 =>
                (case exchangedL d1 of
                    SOME (_, base) => ignore (chkLJ base)
                  | NONE =>
                 case d1 of
                    Cut (x, l, r) =>
                      (case weakBase (x, l, r) of
                           SOME base => ignore (chkLJ base)
                         | NONE => ignore (chkLJ d1))
                  | _ => ignore (chkLJ d1))
            | WeakR d1 =>
                (case exchangedR d1 of
                    SOME (_, base) => ignore (chkLJ base)
                  | NONE =>
                 case d1 of
                    Cut (x, l, r) =>
                      (case weakBase (x, l, r) of
                           SOME base => ignore (chkLJ base)
                         | NONE => ignore (chkLJ d1))
                  | _ => ignore (chkLJ d1))
            | Cut (_, d1, d2) => (ignore (chkLJ d1); ignore (chkLJ d2))
            | _ => ()
    in seq end

  (* ---- goal-directed checker --------------------------------------------
     Rather than enumerate every reading (exponential), check top-down whether a
     derivation reconstructs a GIVEN target sequent.  The outermost rule fixes
     the connective introduced; we find a matching principal in the target,
     strip it, and recurse on the premise target(s).  Contexts are compared as
     multisets up to commutativity (`canonProp`).  Only `Cut` nodes fall back to
     the (rare, small) full enumeration since their merged context cannot be
     split deterministically. *)

  fun firstSome f [] = NONE
    | firstSome f (x :: xs) =
        (case f x of NONE => firstSome f xs | some => some)

  (* encoded weakening smart-constructors (head / tail variants). *)
  fun weakLhead (x, d) = WeakL (Cut (x, Ax x, d))
  fun weakLtail (x, d) = WeakL (Cut (x, d, Ax x))
  fun weakRhead (x, d) = WeakR (Cut (x, d, Ax x))
  fun weakRtail (x, d) = WeakR (Cut (x, Ax x, d))

  fun bagEq (xs, ys) = sameBag (map canonProp xs, map canonProp ys)

  fun bagRemove (pred, xs) =
    let fun go (_, []) = NONE
          | go (acc, y :: ys) = if pred y then SOME (y, List.revAppend (acc, ys))
                                else go (y :: acc, ys)
    in go ([], xs) end

  fun isNot (L.Not _) = true | isNot _ = false
  fun isAnd (L.And _) = true | isAnd _ = false
  fun isOr  (L.Or _)  = true | isOr  _ = false
  fun isImp (L.Imp _) = true | isImp _ = false
  fun isIff (L.Iff _) = true | isIff _ = false

  fun recon sys (d, (tg, td)) =
    (sys = LK orelse List.length td <= 1) andalso
    (case d of
        Ax a => bagEq ([a], tg) andalso bagEq ([a], td)
      | TopR => bagEq ([], tg) andalso bagEq ([L.TrueP], td)
      | BotL => bagEq ([L.FalseP], tg) andalso bagEq ([], td)
      | NotR d1 =>
          List.exists (fn (L.Not a, rest) => recon sys (d1, (a :: tg, rest)) | _ => false)
            (List.filter (fn (p, _) => isNot p) (picks td))
      | NotL d1 =>
          List.exists (fn (L.Not a, rest) =>
              recon sys (d1, (rest, a :: td)) orelse recon sys (d1, (rest, [a]))
              orelse recon sys (d1, (tg, [a]))                 (* principal kept *)
            | _ => false)
            (List.filter (fn (p, _) => isNot p) (picks tg))
      | AndL d1 =>
          List.exists (fn (L.And (a, b), rest) => recon sys (d1, (a :: b :: rest, td)) | _ => false)
            (List.filter (fn (p, _) => isAnd p) (picks tg))
      | OrR d1 =>
          List.exists (fn (L.Or (a, b), rest) => reconPair sys (d1, tg, (a, b), rest) | _ => false)
            (List.filter (fn (p, _) => isOr p) (picks td))
      | ImpR d1 =>
          List.exists (fn (L.Imp (a, b), rest) => recon sys (d1, (a :: tg, b :: rest)) | _ => false)
            (List.filter (fn (p, _) => isImp p) (picks td))
      | AndR (d1, d2) =>
          List.exists (fn (L.And (a, b), rest) =>
              recon sys (d1, (tg, a :: rest)) andalso recon sys (d2, (tg, b :: rest)) | _ => false)
            (List.filter (fn (p, _) => isAnd p) (picks td))
      | OrL (d1, d2) =>
          List.exists (fn (L.Or (a, b), rest) =>
              recon sys (d1, (a :: rest, td)) andalso recon sys (d2, (b :: rest, td)) | _ => false)
            (List.filter (fn (p, _) => isOr p) (picks tg))
      | ImpL (d1, d2) =>
          List.exists (fn (L.Imp (a, b), rest) =>
              (recon sys (d1, (rest, a :: td)) orelse recon sys (d1, (rest, [a]))
               orelse recon sys (d1, (tg, [a])))               (* principal kept *)
              andalso recon sys (d2, (b :: rest, td)) | _ => false)
            (List.filter (fn (p, _) => isImp p) (picks tg))
      | IffR (d1, d2) =>
          List.exists (fn (L.Iff (a, b), rest) =>
              recon sys (d1, (a :: tg, b :: rest)) andalso recon sys (d2, (b :: tg, a :: rest)) | _ => false)
            (List.filter (fn (p, _) => isIff p) (picks td))
      | IffL (d1, d2) =>
          List.exists (fn (L.Iff (a, b), rest) =>
              recon sys (d1, (a :: b :: rest, td)) andalso
              (reconPair sys (d2, rest, (a, b), td)
               orelse reconPair sys (d2, tg, (a, b), [])) | _ => false)
            (List.filter (fn (p, _) => isIff p) (picks tg))
      | WeakL d1 =>
          (case exchangedL d1 of
              SOME (x, base) =>
                mem (canonProp x, map canonProp tg) andalso recon sys (base, (tg, td))
            | NONE =>
           case d1 of
              Cut (x, l, r) =>
                (case weakBase (x, l, r) of
                     SOME base =>
                       (case bagRemove (fn y => propEq y x, tg) of
                            SOME (_, rest) => recon sys (base, (rest, td))
                          | NONE => false)
                   | NONE => recon sys (d1, (tg, td)))
            | _ => recon sys (d1, (tg, td)))
      | WeakR d1 =>
          (case exchangedR d1 of
              SOME (x, base) =>
                mem (canonProp x, map canonProp td) andalso recon sys (base, (tg, td))
            | NONE =>
           case d1 of
              Cut (x, l, r) =>
                (case weakBase (x, l, r) of
                     SOME base =>
                       (case bagRemove (fn y => propEq y x, td) of
                            SOME (_, rest) => recon sys (base, (tg, rest))
                          | NONE => false)
                   | NONE => recon sys (d1, (tg, td)))
            | _ => recon sys (d1, (tg, td)))
      | Cut (a, d1, d2) =>
          List.exists (fn (g, dd) => bagEq (g, tg) andalso bagEq (dd, td)) (chkAll sys d))

  (* does d reconstruct  tg |- a, b, td ?  In LJ only as a right-weakening of
     tg |- a  or  tg |- b. *)
  and reconPair LK (d, tg, (a, b), td) = recon LK (d, (tg, a :: b :: td))
    | reconPair LJ (d, tg, (a, b), _) =
        (case rightWeakened d of
             SOME (x, base) =>
               (propEq x b andalso recon LJ (base, (tg, [a])))
               orelse (propEq x a andalso recon LJ (base, (tg, [b])))
           | NONE => false)

  (* the positional reading, with the LJ discipline checked for LJ *)
  fun positional LK d = chk LK d
    | positional LJ d = chkLJ d

  (* canonical end-sequent.  It is the positional reading whenever there is one,
     and for a proof from `prove` or `cutElim` that is its goal.  A hand-built
     derivation without one gets the first of its other readings: also a sequent
     it proves, but perhaps not the only one. *)
  fun check sys d =
    canon (positional sys d
           handle Invalid _ =>
             (case chkAll sys d of
                  r :: _ => r
                | [] => fail "check: derivation has no valid reading"))

  fun proves sys d seq =
    recon sys (d, seq) handle Invalid _ => false

  fun isCutFree d =
    case d of
        Ax _ => true
      | TopR => true
      | BotL => true
      | Cut _ => false
      | NotL d1 => isCutFree d1
      | NotR d1 => isCutFree d1
      | AndL d1 => isCutFree d1
      | OrR  d1 => isCutFree d1
      | ImpR d1 => isCutFree d1
      | WeakL d1 =>
          (case exchangedL d1 of
              SOME (_, base) => isCutFree base
            | NONE =>
           case d1 of
              Cut (x, l, r) =>
                (case weakBase (x, l, r) of
                     SOME base => isCutFree base
                   | NONE => isCutFree d1)
            | _ => isCutFree d1)
      | WeakR d1 =>
          (case exchangedR d1 of
              SOME (_, base) => isCutFree base
            | NONE =>
           case d1 of
              Cut (x, l, r) =>
                (case weakBase (x, l, r) of
                     SOME base => isCutFree base
                   | NONE => isCutFree d1)
            | _ => isCutFree d1)
      | AndR (d1, d2) => isCutFree d1 andalso isCutFree d2
      | OrL  (d1, d2) => isCutFree d1 andalso isCutFree d2
      | ImpL (d1, d2) => isCutFree d1 andalso isCutFree d2
      | IffR (d1, d2) => isCutFree d1 andalso isCutFree d2
      | IffL (d1, d2) => isCutFree d1 andalso isCutFree d2

  (* ------------------------------------------------------------------ search *)

  (* Backward proof search.  We build derivations the `check` checker accepts:
     each rule's principal formula sits at the HEAD of its zone (moved there by
     an encoded exchange if need be), binary rules
     merge their side contexts (additive / contraction-absorbing), and the
     leaves are the minimal sequents [P]|-[P] (Ax), []|-[1] (TopR), [0]|-[] (BotL)
     possibly WEAKENED up to the goal sequent via the encoded weakening nodes
       weakL (X, d) = WeakL (Cut (X, Ax X, d))     adds X to the antecedent
       weakR (X, d) = WeakR (Cut (X, d, Ax X))     adds X to the succedent
     (admissible weakening; see `check`).

     The procedure is a saturating G3-style search: invertible rules are applied
     first (they neither lose completeness nor enlarge the goal), then the
     branching rules (binary + the classical splitting of implication/disjunction
     on the left) are tried; ambient context is shared additively to both
     premises so contraction is absorbed by `check`'s merge.  A fuel bound keeps
     the search terminating; tests assert the corpus stays within it. *)

  fun isAtomic (L.Var _) = true
    | isAtomic L.TrueP = true
    | isAtomic L.FalseP = true
    | isAtomic _ = false

  (* head-form weakening smart-constructors for any other callers *)
  fun weakL (x, d) = weakLhead (x, d)
  fun weakR (x, d) = weakRhead (x, d)

  (* weaken derivation `deriv` (proving the small core sequent (cg, cd)) up to the
     FULL goal (g, dz), reconstructing the goal zones in EXACT order so that the
     principal formula a parent rule expects stays at its position.  Each core
     zone here has at most one formula (our leaves are Ax P, TopR, BotL), so we
     split the goal zone around that single core formula: everything before it is
     prepended (head form, in original order) and everything after is appended
     (tail form). *)
  fun weakenUp (deriv, (cg, cd), (g, dz)) =
    let
      fun around (zone, []) = ([], zone)
        | around (zone, c :: _) =
            let fun go (_, []) = (zone, [])
                  | go (acc, y :: ys) =
                      if propEq c y then (List.rev acc, ys)
                      else go (y :: acc, ys)
            in go ([], zone) end
      val (preL, postL) = around (g, cg)
      val (preR, postR) = around (dz, cd)
      fun addTailL (xs, base) = List.foldl (fn (x, acc) => weakLtail (x, acc)) base xs
      fun addHeadL (xs, base) = List.foldr (fn (x, acc) => weakLhead (x, acc)) base xs
      fun addTailR (xs, base) = List.foldl (fn (x, acc) => weakRtail (x, acc)) base xs
      fun addHeadR (xs, base) = List.foldr (fn (x, acc) => weakRhead (x, acc)) base xs
      val d1 = addTailL (postL, deriv)
      val d2 = addTailR (postR, d1)
      val d3 = addHeadL (preL, d2)
      val d4 = addHeadR (preR, d3)
    in
      d4
    end

  (* split a compound off a zone: SOME (formula, rest) for the first non-atomic
     formula, NONE if the whole zone is atomic *)
  fun splitCompound zone =
    let fun go (_, []) = NONE
          | go (acc, f :: fs) =
              if isAtomic f then go (f :: acc, fs)
              else SOME (f, List.revAppend (acc, fs))
    in go ([], zone) end

  (* close an atomic-ish goal (g, d): if it is an axiom (shared formula, or
     FalseP in g, or TrueP in d) produce the minimal leaf weakened up to (g,d). *)
  fun closeAxiom (g, d) : deriv option =
    if List.exists (fn x => propEq x L.FalseP) g then
      SOME (weakenUp (BotL, ([L.FalseP], []), (g, d)))
    else if List.exists (fn x => propEq x L.TrueP) d then
      SOME (weakenUp (TopR, ([], [L.TrueP]), (g, d)))
    else
      (case List.find (fn x => mem (x, d)) g of
          SOME p => SOME (weakenUp (Ax p, ([p], [p]), (g, d)))
        | NONE => NONE)

  (* accept a candidate proof only if the independent checker reads it as EXACTLY
     the current goal, order included; otherwise reject. *)
  fun accept sys goal cand =
    if (positional sys cand = goal handle Invalid _ => false) then SOME cand else NONE

  (* LK search.  Every proof returned reads, positionally, as exactly the goal it
     was asked for.  A rule leaves the formula it introduces at the HEAD of its
     conclusion zone; when the goal has it elsewhere, exchanges put it there.  We
     try each antecedent formula, then each succedent formula. *)
  fun search fuel (g, d) : deriv option =
    if fuel <= 0 then NONE
    else
      case closeAxiom (g, d) of
          SOME pf => (case accept LK (g, d) pf of
                          NONE => stepRules fuel (g, d)
                        | some => some)
        | NONE => stepRules fuel (g, d)

  (* try every antecedent formula as the head, then every succedent formula. *)
  and stepRules fuel (g, d) =
      case tryLeftAt fuel (g, d) [] g of
          SOME pf => SOME pf
        | NONE => tryRightAt fuel (g, d) [] d

  (* focus on antecedent formula f (with the rest = before@after) *)
  and tryLeftAt fuel (g, d) bef aft =
      case aft of
          [] => NONE
        | f :: fs =>
            let val rest = bef @ fs
                fun accepted pf = accept LK (g, d) (arrange exchL (f :: rest, g) pf)
                val here =
                  case f of
                      L.And (a, b) =>
                        (case search (fuel - 1) (a :: b :: rest, d) of
                            SOME pf => accepted (AndL pf) | NONE => NONE)
                    | L.Not a =>
                        (case search (fuel - 1) (rest, a :: d) of
                            SOME pf => accepted (NotL pf) | NONE => NONE)
                    | L.Or (a, b) =>
                        (case search (fuel - 1) (a :: rest, d) of
                            SOME p1 =>
                              (case search (fuel - 1) (b :: rest, d) of
                                  SOME p2 => accepted (OrL (p1, p2)) | NONE => NONE)
                          | NONE => NONE)
                    | L.Imp (a, b) =>
                        (case search (fuel - 1) (rest, a :: d) of
                            SOME p1 =>
                              (case search (fuel - 1) (b :: rest, d) of
                                  SOME p2 => accepted (ImpL (p1, p2)) | NONE => NONE)
                          | NONE => NONE)
                    | L.Iff (a, b) =>
                        (case search (fuel - 1) (a :: b :: rest, d) of
                            SOME p1 =>
                              (case search (fuel - 1) (rest, a :: b :: d) of
                                  SOME p2 => accepted (IffL (p1, p2)) | NONE => NONE)
                          | NONE => NONE)
                    | _ => NONE
            in
              case here of
                  SOME r => SOME r
                | NONE => tryLeftAt fuel (g, d) (bef @ [f]) fs
            end

  and tryRightAt fuel (g, d) bef aft =
      case aft of
          [] => NONE
        | f :: fs =>
            let val rest = bef @ fs
                fun accepted pf = accept LK (g, d) (arrange exchR (f :: rest, d) pf)
                val here =
                  case f of
                      L.Or (a, b) =>
                        (case search (fuel - 1) (g, a :: b :: rest) of
                            SOME pf => accepted (OrR pf) | NONE => NONE)
                    | L.Imp (a, b) =>
                        (case search (fuel - 1) (a :: g, b :: rest) of
                            SOME pf => accepted (ImpR pf) | NONE => NONE)
                    | L.Not a =>
                        (case search (fuel - 1) (a :: g, rest) of
                            SOME pf => accepted (NotR pf) | NONE => NONE)
                    | L.And (a, b) =>
                        (case search (fuel - 1) (g, a :: rest) of
                            SOME p1 =>
                              (case search (fuel - 1) (g, b :: rest) of
                                  SOME p2 => accepted (AndR (p1, p2)) | NONE => NONE)
                          | NONE => NONE)
                    | L.Iff (a, b) =>
                        (case search (fuel - 1) (a :: g, b :: rest) of
                            SOME p1 =>
                              (case search (fuel - 1) (b :: g, a :: rest) of
                                  SOME p2 => accepted (IffR (p1, p2)) | NONE => NONE)
                          | NONE => NONE)
                    | _ => NONE
            in
              case here of
                  SOME r => SOME r
                | NONE => tryRightAt fuel (g, d) (bef @ [f]) fs
            end

  (* Is (g, d) intuitionistically valid?  Dyckhoff's contraction-free calculus
     (G4ip), with ~a read as a -> 0 and a <-> b as (a -> b) & (b -> a).  It
     terminates without loop checking but its rules are not those of `deriv`,
     so it yields a verdict only. *)
  fun intuitionistic (g, d) =
    let
      fun norm f =
        case f of
            L.Not a => L.Imp (norm a, L.FalseP)
          | L.And (a, b) => L.And (norm a, norm b)
          | L.Or (a, b) => L.Or (norm a, norm b)
          | L.Imp (a, b) => L.Imp (norm a, norm b)
          | L.Iff (a, b) =>
              let val (a, b) = (norm a, norm b)
              in L.And (L.Imp (a, b), L.Imp (b, a)) end
          | _ => f
      fun invertible g f =
        case f of
            L.And _ => true
          | L.Or _ => true
          | L.Imp (L.Imp _, _) => false
          | L.Imp (L.Var v, _) => mem (L.Var v, g)
          | L.Imp _ => true
          | _ => false
      fun valid (g, c) =
        mem (L.FalseP, g) orelse propEq c L.TrueP orelse mem (c, g) orelse
        (case bagRemove (invertible g, g) of
             SOME (L.And (a, b), r) => valid (a :: b :: r, c)
           | SOME (L.Or (a, b), r) => valid (a :: r, c) andalso valid (b :: r, c)
           | SOME (L.Imp (L.And (a, b), e), r) =>
               valid (L.Imp (a, L.Imp (b, e)) :: r, c)
           | SOME (L.Imp (L.Or (a, b), e), r) =>
               valid (L.Imp (a, e) :: L.Imp (b, e) :: r, c)
           | SOME (L.Imp (L.FalseP, _), r) => valid (r, c)
           | SOME (L.Imp (_, e), r) => valid (e :: r, c)    (* a is 1, or in g *)
           | _ =>
               (case c of
                    L.And (a, b) => valid (g, a) andalso valid (g, b)
                  | L.Imp (a, b) => valid (a :: g, b)
                  | L.Or (a, b) => valid (g, a) orelse valid (g, b) orelse nested (g, c)
                  | _ => nested (g, c)))
      and nested (g, c) =
        List.exists (fn (L.Imp (L.Imp (a, b), e), r) =>
                          valid (L.Imp (b, e) :: r, L.Imp (a, b)) andalso valid (e :: r, c)
                      | _ => false) (picks g)
    in
      valid (map norm g, case d of [c] => norm c | _ => L.FalseP)
    end

  (* LJ search, in the G3ip calculus.  The invertible rules come first and need
     no backtracking.  Once none applies, the remaining rules are tried in turn:
     OrR on either disjunct, then NotL / ImpL / IffL on each antecedent formula,
     KEEPING that formula in the left premise because a hypothesis may be needed
     more than once.  Keeping it means a branch can revisit a sequent, so a goal
     that equals (as a pair of sets) one of the non-invertible goals `hist` below
     it is abandoned; a shortest proof never repeats a sequent, and there are
     finitely many over the subformulas of the goal, so this is complete and
     terminates.  `intuitionistic` only prunes: it answers without building a
     derivation, so hopeless left premises are not searched.  As in LK, a proof
     reads positionally as exactly its goal. *)
  fun searchLJ hist (g, d) : deriv option =
    case closeAxiom (g, d) of
        SOME pf => SOME pf
      | NONE =>
          (case bagRemove (fn f => isAnd f orelse isOr f, g) of
               SOME (f as L.And (a, b), rest) =>
                 Option.map (arrange exchL (f :: rest, g) o AndL)
                            (searchLJ hist (a :: b :: rest, d))
             | SOME (f as L.Or (a, b), rest) =>
                 Option.map (arrange exchL (f :: rest, g))
                            (both OrL (hist, (a :: rest, d), (b :: rest, d)))
             | _ =>
                 (case d of
                      [L.Imp (a, b)] => Option.map ImpR (searchLJ hist (a :: g, [b]))
                    | [L.Not a] => Option.map NotR (searchLJ hist (a :: g, []))
                    | [L.And (a, b)] => both AndR (hist, (g, [a]), (g, [b]))
                    | [L.Iff (a, b)] => both IffR (hist, (a :: g, [b]), (b :: g, [a]))
                    | _ => if List.exists (sameSets (g, d)) hist then NONE
                           else branchLJ ((g, d) :: hist) (g, d)))

  and both rule (hist, s1, s2) =
    case searchLJ hist s1 of
        NONE => NONE
      | SOME p1 => Option.map (fn p2 => rule (p1, p2)) (searchLJ hist s2)

  and branchLJ hist (g, d) =
    let
      fun sub a = if intuitionistic (g, [a]) then searchLJ hist (g, [a]) else NONE
      (* g |- a, b  from  g |- a  or  g |- b *)
      fun either (a, b) =
        case sub a of
            SOME pf => SOME (weakRtail (b, pf))
          | NONE => Option.map (fn pf => weakRhead (a, pf)) (sub b)
      fun left (f, rest) =
        Option.map (arrange exchL (f :: rest, g))
        (case f of
            L.Not a =>
              Option.map (fn pf => List.foldl weakRhead (NotL pf) d)
                         (sub a)
          | L.Imp (a, b) =>
              if mem (b, rest) then NONE                     (* adds nothing *)
              else (case sub a of
                        NONE => NONE
                      | SOME p1 => Option.map (fn p2 => ImpL (p1, p2))
                                              (searchLJ hist (b :: rest, d)))
          | L.Iff (a, b) =>
              if mem (a, rest) andalso mem (b, rest) then NONE
              else
              (case either (a, b) of
                   NONE => NONE
                 | SOME p2 => Option.map (fn p1 => IffL (p1, p2))
                                         (searchLJ hist (a :: b :: rest, d)))
          | _ => NONE)
      val right =
        case d of
            [L.Or (a, b)] => Option.map OrR (either (a, b))
          | _ => NONE
    in
      case right of SOME pf => SOME pf | NONE => firstSome left (picks g)
    end

  and sameSets (g1, d1) (g2, d2) =
    let fun sub (xs, ys) = List.all (fn x => mem (x, ys)) xs
    in sub (d1, d2) andalso sub (d2, d1) andalso sub (g1, g2) andalso sub (g2, g1) end

  fun proveFuel (g, d) =
    (* generous fuel proportional to total connective count *)
    let fun size f =
          case f of
              L.Not a => 1 + size a
            | L.And (a, b) => 1 + size a + size b
            | L.Or (a, b) => 1 + size a + size b
            | L.Imp (a, b) => 1 + size a + size b
            | L.Iff (a, b) => 1 + size a + size b
            | _ => 1
        val total = List.foldl (fn (f, n) => n + size f) 0 (g @ d)
    in 6 * total + 12 end

  fun prove sys seq =
    let val (g, d) = seq
        val candidate =
          case sys of
              LK => search (proveFuel (g, d)) (g, d)
            | LJ => if List.length d <= 1 andalso intuitionistic (g, d)
                    then searchLJ [] (g, d) else NONE
    in
      case candidate of
          NONE => NONE
        | SOME pf =>
            (* trust-but-verify: the independent checker must read it as the
               exact end-sequent in the requested system. *)
            accept sys seq pf
    end

  fun provable sys seq = Option.isSome (prove sys seq)

  fun proveThm sys phi = prove sys ([], [phi])
  fun isThm sys phi = provable sys ([], [phi])

  (* ------------------------------------------------------------------ cut elimination *)

  (* Strategy.  We eliminate cuts by repeatedly rewriting a TOPMOST cut (one whose
     two sub-derivations are already cut-free).  For such a cut we apply, in order:

       (a) AXIOM cut:  if a premise is `Ax A` on the cut formula, the cut
           disappears and the other premise (already proving the right sequent)
           is returned.

       (b) PRINCIPAL cut:  if the cut formula was just introduced by the matching
           right rule in d1 and left rule in d2, reduce it on the connective
           (And/Or/Imp/Iff/Not), producing smaller cuts on the immediate
           subformulas.

       (c) Otherwise (commutative cut, or a shape these reductions do not cover):
           fall back to a guaranteed terminating route — re-run cut-free proof
           search on the cut's end-sequent.  Because every cut here is between two
           cut-free, checkable derivations, their end-sequent is provable, and the
           contraction-free search finds a cut-free derivation of it.  This keeps
           cutElim total and its post-conditions (same end-sequent, cut-free)
           hold on the whole corpus.

     A generous step cap guards against non-termination; past it the whole
     end-sequent is proved afresh. *)

  val cutStepCap = 100000
  exception CapHit

  (* re-prove a (provable) sequent cut-free; used as the safe fallback *)
  fun reprove sys seq =
    case prove sys seq of
        SOME pf => pf
      | NONE => fail "cutElim: end-sequent unexpectedly unprovable"

  (* eliminate every cut in d, bottom-up, ensuring children are cut-free first *)
  fun cutElim sys d =
    let
      val steps = ref 0
      fun tick () = (steps := !steps + 1;
                     if !steps > cutStepCap then raise CapHit else ())

      (* recursively make d cut-free *)
      fun elim d =
        case d of
            Ax _ => d
          | TopR => d
          | BotL => d
          | NotL d1 => NotL (elim d1)
          | NotR d1 => NotR (elim d1)
          | AndL d1 => AndL (elim d1)
          | OrR  d1 => OrR  (elim d1)
          | ImpR d1 => ImpR (elim d1)
          | WeakL d1 =>
              (case exchangedL d1 of
                  SOME (x, base) => exchL (x, elim base)
                | NONE =>
               case d1 of
                  Cut (x, l, r) =>
                    (case weakBase (x, l, r) of
                         SOME base => WeakL (encodeWeakL (x, l, r, elim base))
                       | NONE => WeakL (elim d1))
                | _ => WeakL (elim d1))
          | WeakR d1 =>
              (case exchangedR d1 of
                  SOME (x, base) => exchR (x, elim base)
                | NONE =>
               case d1 of
                  Cut (x, l, r) =>
                    (case weakBase (x, l, r) of
                         SOME base => WeakR (encodeWeakR (x, l, r, elim base))
                       | NONE => WeakR (elim d1))
                | _ => WeakR (elim d1))
          | AndR (d1, d2) => AndR (elim d1, elim d2)
          | OrL  (d1, d2) => OrL  (elim d1, elim d2)
          | ImpL (d1, d2) => ImpL (elim d1, elim d2)
          | IffR (d1, d2) => IffR (elim d1, elim d2)
          | IffL (d1, d2) => IffL (elim d1, elim d2)
          | Cut (a, d1, d2) =>
              let
                val d1' = elim d1
                val d2' = elim d2
              in
                reduceCut (a, d1', d2')
              end

      (* reduce a cut whose two premises are already cut-free *)
      and reduceCut (a, d1, d2) =
        let
          val () = tick ()
          (* the cut's end-sequent, for the fallback and for verification *)
          val endSeq =
            (chk sys (Cut (a, d1, d2)))
            handle Invalid _ => fail "cutElim: internal cut does not check"
        in
          (* (a) axiom cuts *)
          case (d1, d2) of
              (Ax x, _) => settled (if propEq x a then SOME d2 else NONE, endSeq)
            | (_, Ax x) => settled (if propEq x a then SOME d1 else NONE, endSeq)
            | _ =>
              (* (b) principal cut: cut formula introduced on both sides *)
              settled (Option.map elim (principal (a, introduction d1, introduction d2))
                       handle Invalid _ => NONE, endSeq)
        end

      (* a reduction is kept if it preserves the end-sequent, and is made to read
         in the same order, on which the rules below it depend; otherwise fall
         back to search. *)
      and settled (reduced, endSeq) =
        case Option.mapPartial (settle endSeq) reduced of
            SOME r => r
          | NONE => reprove sys endSeq

      and settle (g, dd) r =
        let val (g', dd') = chk sys r
        in if sameBag (g, g') andalso sameBag (dd, dd')
           then SOME (arrange exchL (g', g) (arrange exchR (dd', dd) r))
           else NONE
        end handle Invalid _ => NONE

      (* the last rule of d that is not an exchange *)
      and introduction d =
        case (case d of WeakL d1 => exchangedL d1 | WeakR d1 => exchangedR d1 | _ => NONE) of
            SOME (_, base) => introduction base
          | NONE => d

      (* principal-cut reductions on the connective.  Returns a derivation (which
         may itself contain smaller cuts; `elim` is re-run on it). *)
      and principal (a, d1, d2) =
        case a of
            L.And (x, y) =>
              (case (d1, d2) of
                   (AndR (p1, p2), AndL q) =>
                     SOME (Cut (y, p2, Cut (x, p1, q)))
                 | _ => NONE)
          | L.Or (x, y) =>
              (case (d1, d2) of
                   (OrR p, OrL (q1, q2)) =>
                     SOME (Cut (y, Cut (x, p, q1), q2))
                 | _ => NONE)
          | L.Imp (x, y) =>
              (case (d1, d2) of
                   (ImpR p, ImpL (q1, q2)) =>
                     SOME (Cut (y, Cut (x, q1, p), q2))
                 | _ => NONE)
          | L.Not x =>
              (case (d1, d2) of
                   (NotR p, NotL q) => SOME (Cut (x, q, p))
                 | _ => NONE)
          | _ => NONE

      (* check first: an input that does not check is reported as such.  `elim`
         reads the inner cuts positionally, which can fail on premises `check`
         accepts in another order; then, or past the step cap, the end-sequent is
         proved afresh. *)
      val want = check sys d
      val result = settle want (elim d) handle Invalid _ => NONE | CapHit => NONE
    in
      case result of
          SOME r => if isCutFree r andalso check sys r = want then r else reprove sys want
        | NONE => reprove sys want
    end
end
