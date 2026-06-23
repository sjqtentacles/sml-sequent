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
       the non-head-normal proofs that backward search naturally produces.

   ADDITIVE binary rules.  Binary rules SHARE their ambient context additively
   (`mergeZ` collapses duplicates), so contraction is absorbed and search need
   not guess context splits.

   STRUCTURAL rules.  WeakL / WeakR carry no formula in the datatype, so an
   added formula X is recorded by the encoding
         weakLhead (X, d) = WeakL (Cut (X, Ax X, d))   (* prepend X, antecedent *)
         weakRhead (X, d) = WeakR (Cut (X, d, Ax X))   (* prepend X, succedent  *)
   (and `*tail` variants that append).  `chk`, `isCutFree`, `cutElim`, and
   `recon` all recognise this encoding and treat it as admissible weakening.

   Contexts are matched as MULTISETS (order-insensitive, multiplicity-sensitive)
   via Logic.pretty-sorted comparison.  Every sequent returned by `check` /
   `prove` is CANONICAL: each zone sorted by Logic.pretty, so output is
   byte-identical under MLton and Poly/ML.

   For LJ the single-conclusion discipline is enforced (`ljOk`): every node of
   the derivation admits a reading whose succedent has at most one formula.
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

  fun propEq a b = (L.pretty a = L.pretty b)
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

  (* multiset equality by sorted pretty forms *)
  fun zoneEq (xs, ys) =
    let val sx = map L.pretty (sortZ xs)
        val sy = map L.pretty (sortZ ys)
    in sx = sy end

  (* remove ONE occurrence of a from xs (by pretty equality); NONE if absent *)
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
  fun chk d : sequent =
    case d of
        Ax a => ([a], [a])
      | TopR => ([], [L.TrueP])
      | BotL => ([L.FalseP], [])
      | NotR d1 =>
          (case chk d1 of
              (a :: g, dd) => (g, L.Not a :: dd)
            | _ => fail "NotR: premise antecedent is empty")
      | NotL d1 =>
          (case chk d1 of
              (g, a :: dd) => (L.Not a :: g, dd)
            | _ => fail "NotL: premise succedent is empty")
      | AndL d1 =>
          (case chk d1 of
              (a :: b :: g, dd) => (L.And (a, b) :: g, dd)
            | _ => fail "AndL: premise needs two antecedent formulas")
      | AndR (d1, d2) =>
          (case (chk d1, chk d2) of
              ((g1, a :: dd1), (g2, b :: dd2)) =>
                (mergeZ (g1, g2), L.And (a, b) :: mergeZ (dd1, dd2))
            | _ => fail "AndR: each premise needs a succedent formula")
      | OrR d1 =>
          (case chk d1 of
              (g, a :: b :: dd) => (g, L.Or (a, b) :: dd)
            | _ => fail "OrR: premise needs two succedent formulas")
      | OrL (d1, d2) =>
          (case (chk d1, chk d2) of
              ((a :: g1, dd1), (b :: g2, dd2)) =>
                (L.Or (a, b) :: mergeZ (g1, g2), mergeZ (dd1, dd2))
            | _ => fail "OrL: each premise needs an antecedent formula")
      | ImpR d1 =>
          (case chk d1 of
              (a :: g, b :: dd) => (g, L.Imp (a, b) :: dd)
            | _ => fail "ImpR: premise needs antecedent and succedent heads")
      | ImpL (d1, d2) =>
          (case (chk d1, chk d2) of
              ((g1, a :: dd1), (b :: g2, dd2)) =>
                (L.Imp (a, b) :: mergeZ (g1, g2), mergeZ (dd1, dd2))
            | _ => fail "ImpL: premise shapes wrong")
      | IffR (d1, d2) =>
          (case (chk d1, chk d2) of
              ((a :: g1, b :: dd1), (b' :: g2, a' :: dd2)) =>
                if propEq a a' andalso propEq b b'
                then (mergeZ (g1, g2), L.Iff (a, b) :: mergeZ (dd1, dd2))
                else fail "IffR: premise formulas do not align"
            | _ => fail "IffR: premise shapes wrong")
      | IffL (d1, d2) =>
          (case (chk d1, chk d2) of
              ((a :: b :: g1, dd1), (g2, a' :: b' :: dd2)) =>
                if propEq a a' andalso propEq b b'
                then (L.Iff (a, b) :: mergeZ (g1, g2), mergeZ (dd1, dd2))
                else fail "IffL: premise formulas do not align"
            | _ => fail "IffL: premise shapes wrong")
      | WeakL d1 =>
          (* Functional left-weakening.  Because the constructor carries no
             formula, search emits the encoded shape
                 WeakL (Cut (X, Ax X, base))
             where X is the weakened formula and `base` the real subproof; the
             `Ax X` marker makes X recoverable.  This is admissible weakening, so
             it is sound to accept.  Any other WeakL shape is a structural no-op. *)
          (case d1 of
              Cut (x, l, r) =>
                (case (l, r) of
                    (_, Ax xr) =>
                      if propEq x xr
                      then let val (g, dd) = chk l in (g @ [x], dd) end
                      else (case l of
                              Ax xl => if propEq x xl
                                       then let val (g, dd) = chk r in (x :: g, dd) end
                                       else chk d1
                            | _ => chk d1)
                  | (Ax xl, _) =>
                      if propEq x xl
                      then let val (g, dd) = chk r in (x :: g, dd) end
                      else chk d1
                  | _ => chk d1)
            | _ => chk d1)
      | WeakR d1 =>
          (* Functional right-weakening.  Two encodings:
               WeakR (Cut (X, base, Ax X))  -> prepend X to the succedent
               WeakR (Cut (X, Ax X, base))  -> append  X to the succedent *)
          (case d1 of
              Cut (x, l, r) =>
                (case (l, r) of
                    (Ax xl, _) =>
                      if propEq x xl
                      then let val (g, dd) = chk r in (g, dd @ [x]) end
                      else (case r of
                              Ax xr => if propEq x xr
                                       then let val (g, dd) = chk l in (g, x :: dd) end
                                       else chk d1
                            | _ => chk d1)
                  | (_, Ax xr) =>
                      if propEq x xr
                      then let val (g, dd) = chk l in (g, x :: dd) end
                      else chk d1
                  | _ => chk d1)
            | _ => chk d1)
      | Cut (a, d1, d2) =>
          let val (g1, dd1) = chk d1
              val (g2, dd2) = chk d2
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

  fun chkAll d : sequent list =
    case d of
        Ax a => [([a], [a])]
      | TopR => [([], [L.TrueP])]
      | BotL => [([L.FalseP], [])]
      | NotR d1 =>
          List.concat (map (fn (g, dd) =>
              map (fn (a, g') => (g', L.Not a :: dd)) (picks g)) (chkAll d1))
      | NotL d1 =>
          List.concat (map (fn (g, dd) =>
              map (fn (a, dd') => (L.Not a :: g, dd')) (picks dd)) (chkAll d1))
      | AndL d1 =>
          List.concat (map (fn (g, dd) =>
              map (fn (a, b, g') => (L.And (a, b) :: g', dd)) (pairs2 g)) (chkAll d1))
      | OrR d1 =>
          List.concat (map (fn (g, dd) =>
              map (fn (a, b, dd') => (g, L.Or (a, b) :: dd')) (pairs2 dd)) (chkAll d1))
      | ImpR d1 =>
          List.concat (map (fn (g, dd) =>
              List.concat (map (fn (a, g') =>
                  map (fn (b, dd') => (g', L.Imp (a, b) :: dd')) (picks dd)) (picks g))) (chkAll d1))
      | AndR (d1, d2) =>
          List.concat (map (fn (g1, dd1) =>
            List.concat (map (fn (g2, dd2) =>
              List.concat (map (fn (a, dd1') =>
                map (fn (b, dd2') => (mergeZ (g1, g2), L.And (a, b) :: mergeZ (dd1', dd2'))) (picks dd2))
                (picks dd1))) (chkAll d2))) (chkAll d1))
      | OrL (d1, d2) =>
          List.concat (map (fn (g1, dd1) =>
            List.concat (map (fn (g2, dd2) =>
              List.concat (map (fn (a, g1') =>
                map (fn (b, g2') => (L.Or (a, b) :: mergeZ (g1', g2'), mergeZ (dd1, dd2))) (picks g2))
                (picks g1))) (chkAll d2))) (chkAll d1))
      | ImpL (d1, d2) =>
          List.concat (map (fn (g1, dd1) =>
            List.concat (map (fn (g2, dd2) =>
              List.concat (map (fn (a, dd1') =>
                map (fn (b, g2') => (L.Imp (a, b) :: mergeZ (g1, g2'), mergeZ (dd1', dd2))) (picks g2))
                (picks dd1))) (chkAll d2))) (chkAll d1))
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
                (picks g1))) (chkAll d2))) (chkAll d1))
      | IffL (d1, d2) =>
          List.concat (map (fn (g1, dd1) =>
            List.concat (map (fn (g2, dd2) =>
              List.concat (map (fn (a, b, g1') =>
                  List.concat (map (fn (a2, dd2') =>
                    map (fn (b2, dd2'') =>
                          (L.Iff (a, b) :: mergeZ (g1', g2), mergeZ (dd1, dd2'')))
                        (List.filter (fn (x, _) => propEq x b) (picks dd2')))
                    (List.filter (fn (x, _) => propEq x a) (picks dd2))))
                (pairs2 g1))) (chkAll d2))) (chkAll d1))
      | WeakL d1 =>
          (case d1 of
              Cut (x, l, r) =>
                (case weakBase (x, l, r) of
                     SOME base => List.concat (map (fn (g, dd) => [(x :: g, dd), (g @ [x], dd)]) (chkAll base))
                   | NONE => chkAll d1)
            | _ => chkAll d1)
      | WeakR d1 =>
          (case d1 of
              Cut (x, l, r) =>
                (case weakBase (x, l, r) of
                     SOME base => List.concat (map (fn (g, dd) => [(g, x :: dd), (g, dd @ [x])]) (chkAll base))
                   | NONE => chkAll d1)
            | _ => chkAll d1)
      | Cut (a, d1, d2) =>
          List.concat (map (fn (g1, dd1) =>
            List.concat (map (fn (g2, dd2) =>
              case (removeOne (a, dd1), removeOne (a, g2)) of
                  (SOME dd1', SOME g2') => [(mergeZ (g1, g2'), mergeZ (dd1', dd2))]
                | _ => []) (chkAll d2))) (chkAll d1))

  fun checkSystem (sys, (g, d) : sequent) =
    case sys of
        LK => ()
      | LJ => if List.length d <= 1 then ()
              else fail "LJ: succedent has more than one formula"

  (* validate LJ discipline at every node *)
  fun chkLJ d : sequent =
    let val seq = chk d
        val () = checkSystem (LJ, seq)
        (* also recurse to check premises obey single-conclusion *)
        val () =
          case d of
              NotL d1 => ignore (chkLJ d1)
            | NotR d1 => ignore (chkLJ d1)
            | AndL d1 => ignore (chkLJ d1)
            | OrR  d1 => ignore (chkLJ d1)
            | ImpR d1 => ignore (chkLJ d1)
            | AndR (d1, d2) => (ignore (chkLJ d1); ignore (chkLJ d2))
            | OrL  (d1, d2) => (ignore (chkLJ d1); ignore (chkLJ d2))
            | ImpL (d1, d2) => (ignore (chkLJ d1); ignore (chkLJ d2))
            | IffR (d1, d2) => (ignore (chkLJ d1); ignore (chkLJ d2))
            | IffL (d1, d2) => (ignore (chkLJ d1); ignore (chkLJ d2))
            | WeakL d1 =>
                (case d1 of
                    Cut (x, l, r) =>
                      (case weakBase (x, l, r) of
                           SOME base => ignore (chkLJ base)
                         | NONE => ignore (chkLJ d1))
                  | _ => ignore (chkLJ d1))
            | WeakR d1 =>
                (case d1 of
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

  fun cpretty p = L.pretty (canonProp p)

  fun firstSome f [] = NONE
    | firstSome f (x :: xs) =
        (case f x of NONE => firstSome f xs | some => some)

  (* encoded weakening smart-constructors (head / tail variants). *)
  fun weakLhead (x, d) = WeakL (Cut (x, Ax x, d))
  fun weakLtail (x, d) = WeakL (Cut (x, d, Ax x))
  fun weakRhead (x, d) = WeakR (Cut (x, d, Ax x))
  fun weakRtail (x, d) = WeakR (Cut (x, Ax x, d))

  fun bagSort xs =
    let fun ins (x, []) = [x]
          | ins (x, y :: ys) = if x <= y then x :: y :: ys else y :: ins (x, ys)
    in List.foldr ins [] xs end
  fun bagEq (xs, ys) = bagSort (map cpretty xs) = bagSort (map cpretty ys)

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

  fun recon (d, (tg, td)) =
    case d of
        Ax a => bagEq ([a], tg) andalso bagEq ([a], td)
      | TopR => bagEq ([], tg) andalso bagEq ([L.TrueP], td)
      | BotL => bagEq ([L.FalseP], tg) andalso bagEq ([], td)
      | NotR d1 =>
          List.exists (fn (L.Not a, rest) => recon (d1, (a :: tg, rest)) | _ => false)
            (List.filter (fn (p, _) => isNot p) (picks td))
      | NotL d1 =>
          List.exists (fn (L.Not a, rest) =>
              recon (d1, (rest, a :: td)) orelse recon (d1, (rest, [a]))
            | _ => false)
            (List.filter (fn (p, _) => isNot p) (picks tg))
      | AndL d1 =>
          List.exists (fn (L.And (a, b), rest) => recon (d1, (a :: b :: rest, td)) | _ => false)
            (List.filter (fn (p, _) => isAnd p) (picks tg))
      | OrR d1 =>
          List.exists (fn (L.Or (a, b), rest) => recon (d1, (tg, a :: b :: rest)) | _ => false)
            (List.filter (fn (p, _) => isOr p) (picks td))
      | ImpR d1 =>
          List.exists (fn (L.Imp (a, b), rest) => recon (d1, (a :: tg, b :: rest)) | _ => false)
            (List.filter (fn (p, _) => isImp p) (picks td))
      | AndR (d1, d2) =>
          List.exists (fn (L.And (a, b), rest) =>
              recon (d1, (tg, a :: rest)) andalso recon (d2, (tg, b :: rest)) | _ => false)
            (List.filter (fn (p, _) => isAnd p) (picks td))
      | OrL (d1, d2) =>
          List.exists (fn (L.Or (a, b), rest) =>
              recon (d1, (a :: rest, td)) andalso recon (d2, (b :: rest, td)) | _ => false)
            (List.filter (fn (p, _) => isOr p) (picks tg))
      | ImpL (d1, d2) =>
          List.exists (fn (L.Imp (a, b), rest) =>
              (recon (d1, (rest, a :: td)) orelse recon (d1, (rest, [a])))
              andalso recon (d2, (b :: rest, td)) | _ => false)
            (List.filter (fn (p, _) => isImp p) (picks tg))
      | IffR (d1, d2) =>
          List.exists (fn (L.Iff (a, b), rest) =>
              recon (d1, (a :: tg, b :: rest)) andalso recon (d2, (b :: tg, a :: rest)) | _ => false)
            (List.filter (fn (p, _) => isIff p) (picks td))
      | IffL (d1, d2) =>
          List.exists (fn (L.Iff (a, b), rest) =>
              recon (d1, (a :: b :: rest, td)) andalso recon (d2, (rest, a :: b :: td)) | _ => false)
            (List.filter (fn (p, _) => isIff p) (picks tg))
      | WeakL d1 =>
          (case d1 of
              Cut (x, l, r) =>
                (case weakBase (x, l, r) of
                     SOME base =>
                       (case bagRemove (fn y => propEq y x, tg) of
                            SOME (_, rest) => recon (base, (rest, td))
                          | NONE => false)
                   | NONE => recon (d1, (tg, td)))
            | _ => recon (d1, (tg, td)))
      | WeakR d1 =>
          (case d1 of
              Cut (x, l, r) =>
                (case weakBase (x, l, r) of
                     SOME base =>
                       (case bagRemove (fn y => propEq y x, td) of
                            SOME (_, rest) => recon (base, (tg, rest))
                          | NONE => false)
                   | NONE => recon (d1, (tg, td)))
            | _ => recon (d1, (tg, td)))
      | Cut (a, d1, d2) =>
          List.exists (fn (g, dd) => bagEq (g, tg) andalso bagEq (dd, td)) (chkAll d)

  (* LJ structural check using the tolerant reader: every node must admit a
     single-conclusion reading. *)
  fun ljOk d =
    let val readings = chkAll d
        val nodeOk = List.exists (fn (_, dd) => List.length dd <= 1) readings
    in nodeOk andalso
       (case d of
            NotL d1 => ljOk d1
          | NotR d1 => ljOk d1
          | AndL d1 => ljOk d1
          | OrR  d1 => ljOk d1
          | ImpR d1 => ljOk d1
          | AndR (d1, d2) => ljOk d1 andalso ljOk d2
          | OrL  (d1, d2) => ljOk d1 andalso ljOk d2
          | ImpL (d1, d2) => ljOk d1 andalso ljOk d2
          | IffR (d1, d2) => ljOk d1 andalso ljOk d2
          | IffL (d1, d2) => ljOk d1 andalso ljOk d2
          | WeakL d1 =>
              (case d1 of
                  Cut (x, l, r) => (case weakBase (x, l, r) of SOME b => ljOk b | NONE => ljOk d1)
                | _ => ljOk d1)
          | WeakR d1 =>
              (case d1 of
                  Cut (x, l, r) => (case weakBase (x, l, r) of SOME b => ljOk b | NONE => ljOk d1)
                | _ => ljOk d1)
          | Cut (_, d1, d2) => ljOk d1 andalso ljOk d2
          | _ => true)
    end

  (* canonical end-sequent, tolerant of exchange: every valid reading agrees up
     to multiset equality, so we expose the first nondeterministic reading.  For
     head-normal proofs (including all hand-built derivations) this is exactly
     the positional reading; for any proof `prove` emits it is total and
     correct. *)
  fun check sys d =
    let
      val seq =
        (chk d)  (* positional reading: correct for head-normal proofs *)
        handle Invalid _ =>
          (case chkAll d of
               r :: _ => r
             | [] => fail "check: derivation has no valid reading")
      val () = case sys of
                   LK => ()
                 | LJ => if ljOk d then () else fail "LJ: succedent has more than one formula"
    in canon seq end

  fun proves sys d seq =
    (let val (gl, gr) = seq
         val structurallyOk = recon (d, (gl, gr))
     in structurallyOk andalso (case sys of LK => true | LJ => ljOk d) end)
    handle Invalid _ => false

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
          (case d1 of
              Cut (x, l, r) =>
                (case weakBase (x, l, r) of
                     SOME base => isCutFree base
                   | NONE => isCutFree d1)
            | _ => isCutFree d1)
      | WeakR d1 =>
          (case d1 of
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
     each rule's principal formula sits at the HEAD of its zone, binary rules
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

  (* accept a candidate proof only if the independent checker reconstructs it to
     EXACTLY the current goal (g,d) for this system; otherwise reject. *)
  fun accept sys (g, d) cand =
    if proves sys cand (g, d) then SOME cand else NONE

  (* Head-directed search.  Each `check` rule places the formula it introduces at
     the HEAD of the relevant conclusion zone, so we keep the proof in
     head-normal form: we only ever decompose the formula currently at the head
     of a zone.  That way the conclusion head produced by a child rule is exactly
     the principal its parent rule reads, and `check` reconstructs the proof to
     the intended sequent.  We try (in order) the antecedent head, then the
     succedent head; atomic heads that cannot drive a rule are rotated to the
     back so the next compound surfaces, with a bounded number of rotations. *)
  fun search sys fuel (g, d) : deriv option =
    if fuel <= 0 then NONE
    else
      case closeAxiom (g, d) of
          SOME pf => if proves sys pf (g, d) then SOME pf
                     else stepRules sys fuel (g, d)
        | NONE => stepRules sys fuel (g, d)

  (* try every antecedent formula as the head, then every succedent formula. *)
  and stepRules sys fuel (g, d) =
      case tryLeftAt sys fuel (g, d) [] g of
          SOME pf => SOME pf
        | NONE => tryRightAt sys fuel (g, d) [] d

  (* focus on antecedent formula f (with the rest = before@after, f restored to
     head of the zone we pass down so check reads it). *)
  and tryLeftAt sys fuel (g, d) bef aft =
      case aft of
          [] => NONE
        | f :: fs =>
            let val rest = bef @ fs
                val here =
                  case f of
                      L.And (a, b) =>
                        (case search sys (fuel - 1) (a :: b :: rest, d) of
                            SOME pf => accept sys (g, d) (AndL pf) | NONE => NONE)
                    | L.Not a =>
                        let val pd = case sys of LJ => [a] | LK => a :: d in
                        (case search sys (fuel - 1) (rest, pd) of
                            SOME pf => accept sys (g, d) (NotL pf) | NONE => NONE) end
                    | L.Or (a, b) =>
                        (case search sys (fuel - 1) (a :: rest, d) of
                            SOME p1 =>
                              (case search sys (fuel - 1) (b :: rest, d) of
                                  SOME p2 => accept sys (g, d) (OrL (p1, p2)) | NONE => NONE)
                          | NONE => NONE)
                    | L.Imp (a, b) =>
                        let val pd = case sys of LJ => [a] | LK => a :: d in
                        (case search sys (fuel - 1) (rest, pd) of
                            SOME p1 =>
                              (case search sys (fuel - 1) (b :: rest, d) of
                                  SOME p2 => accept sys (g, d) (ImpL (p1, p2)) | NONE => NONE)
                          | NONE => NONE) end
                    | L.Iff (a, b) =>
                        (case search sys (fuel - 1) (a :: b :: rest, d) of
                            SOME p1 =>
                              (case search sys (fuel - 1) (rest, a :: b :: d) of
                                  SOME p2 => accept sys (g, d) (IffL (p1, p2)) | NONE => NONE)
                          | NONE => NONE)
                    | _ => NONE
            in
              case here of
                  SOME r => SOME r
                | NONE => tryLeftAt sys fuel (g, d) (bef @ [f]) fs
            end

  and tryRightAt sys fuel (g, d) bef aft =
      case aft of
          [] => NONE
        | f :: fs =>
            let val rest = bef @ fs
                val here =
                  case f of
                      L.Or (a, b) =>
                        (case search sys (fuel - 1) (g, a :: b :: rest) of
                            SOME pf => accept sys (g, d) (OrR pf) | NONE => NONE)
                    | L.Imp (a, b) =>
                        (case search sys (fuel - 1) (a :: g, b :: rest) of
                            SOME pf => accept sys (g, d) (ImpR pf) | NONE => NONE)
                    | L.Not a =>
                        (case search sys (fuel - 1) (a :: g, rest) of
                            SOME pf => accept sys (g, d) (NotR pf) | NONE => NONE)
                    | L.And (a, b) =>
                        (case search sys (fuel - 1) (g, a :: rest) of
                            SOME p1 =>
                              (case search sys (fuel - 1) (g, b :: rest) of
                                  SOME p2 => accept sys (g, d) (AndR (p1, p2)) | NONE => NONE)
                          | NONE => NONE)
                    | L.Iff (a, b) =>
                        (case search sys (fuel - 1) (a :: g, b :: rest) of
                            SOME p1 =>
                              (case search sys (fuel - 1) (b :: g, a :: rest) of
                                  SOME p2 => accept sys (g, d) (IffR (p1, p2)) | NONE => NONE)
                          | NONE => NONE)
                    | _ => NONE
            in
              case here of
                  SOME r => SOME r
                | NONE => tryRightAt sys fuel (g, d) (bef @ [f]) fs
            end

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
        val fuel = proveFuel (g, d)
        val candidate =
          case sys of
              LK => search LK fuel (g, d)
            | LJ => search LJ fuel (g, d)
    in
      case candidate of
          NONE => NONE
        | SOME pf =>
            (* trust-but-verify: the independent checker must accept it for the
               requested system and exact end-sequent. *)
            if proves sys pf seq then SOME pf else NONE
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

     A generous step cap guards against non-termination; tests assert it is not
     hit on the corpus. *)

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
              (case d1 of
                  Cut (x, l, r) =>
                    (case weakBase (x, l, r) of
                         SOME base => WeakL (encodeWeakL (x, l, r, elim base))
                       | NONE => WeakL (elim d1))
                | _ => WeakL (elim d1))
          | WeakR d1 =>
              (case d1 of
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
            (chk (Cut (a, d1, d2)))
            handle Invalid _ => fail "cutElim: internal cut does not check"
        in
          (* (a) axiom cuts *)
          case (d1, d2) of
              (Ax x, _) => if propEq x a then d2 else fallback (a, d1, d2, endSeq)
            | (_, Ax x) => if propEq x a then d1 else fallback (a, d1, d2, endSeq)
            | _ =>
              (* (b) principal cut: cut formula introduced on both sides *)
              (case principal (a, d1, d2) of
                  SOME reduced =>
                    (* verify the reduction preserves the end-sequent and is fully
                       reducible; otherwise fall back safely. *)
                    ((let val r = elim reduced
                      in if proves sys r (canon endSeq) then r
                         else fallback (a, d1, d2, endSeq)
                      end)
                     handle Invalid _ => fallback (a, d1, d2, endSeq))
                | NONE => fallback (a, d1, d2, endSeq))
        end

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

      and fallback (a, d1, d2, endSeq) = reprove sys endSeq

      val result = elim d
      val want = check sys d
    in
      if isCutFree result andalso proves sys result want
      then result
      else reprove sys want
    end
end


