(* sml-sequent demo

   A short tour of the Gentzen LK / LJ sequent calculus: proof search,
   independent derivation checking, cut elimination, and cross-validation
   against sml-logic's truth-table tautology checker.

   Output is fully deterministic (no clock / randomness / FFI), so MLton and
   Poly/ML produce byte-identical stdout. *)

structure L = Logic
structure S = Sequent

fun line s = print (s ^ "\n")
fun hdr s = (line ""; line s; line (CharVector.tabulate (size s, fn _ => #"-")))

fun sysName S.LK = "LK" | sysName S.LJ = "LJ"

(* Decide a formula as a theorem in `sys` and report provability. *)
fun showThm sys src =
  let
    val phi = L.parse src
    val tag = sysName sys ^ "  |- " ^ L.pretty phi
  in
    if S.isThm sys phi
    then line ("  provable      " ^ tag)
    else line ("  not provable  " ^ tag)
  end

fun main () =
let

val () = line "=== sml-sequent: Gentzen LK / LJ with cut elimination ==="

val () = hdr "Classical (LK) theorems"
val () = List.app (showThm S.LK)
  [ "p -> p"
  , "p | ~p"                              (* excluded middle *)
  , "((p -> q) -> p) -> p"                (* Peirce's law *)
  , "~~p -> p"                            (* double negation elimination *)
  , "~(p & q) -> (~p | ~q)"              (* De Morgan *)
  , "(p -> (q -> r)) -> ((p -> q) -> (p -> r))" ]  (* S combinator *)

val () = hdr "Intuitionistic (LJ): constructive theorems only"
val () = List.app (showThm S.LJ)
  [ "p -> p"
  , "p & q -> p"
  , "(p -> (q -> r)) -> ((p -> q) -> (p -> r))"   (* S: holds in LJ *)
  , "p | ~p"                              (* excluded middle: NOT an LJ theorem *)
  , "((p -> q) -> p) -> p"                (* Peirce: NOT an LJ theorem *)
  , "~~p -> p" ]                          (* DNE: NOT an LJ theorem *)

val () = hdr "Independent derivation checking"

(* The checker reconstructs the end-sequent of a derivation bottom-up and
   validates every rule.  Here are a few hand-built head-normal derivations. *)
val A = L.Var "A"
val () =
  let
    fun show (name, d) =
      line ("  " ^ name ^ ":  " ^ S.sequentToString (S.check S.LK d))
  in
    show ("Ax A",            S.Ax A);
    show ("ImpR (Ax A)",     S.ImpR (S.Ax A));        (* |- A -> A *)
    show ("NotR (Ax A)",     S.NotR (S.Ax A));        (* |- ~A, A *)
    show ("OrR (NotR (Ax A))", S.OrR (S.NotR (S.Ax A)))  (* |- ~A | A *)
  end

val () = hdr "Cut elimination preserves the end-sequent"

val () =
  let
    (* Chain modus ponens via a cut on q: from p, p->q |- q  and  q, q->r |- r,
       cut on q to obtain  p, p->q, q->r |- r. *)
    val p = L.parse "p" and q = L.parse "q" and r = L.parse "r"
    val pq = L.parse "p -> q" and qr = L.parse "q -> r"
    (* valOf keeps the bindings exhaustive: Poly/ML's use-loading would print
       a nonexhaustive-binding warning to stdout, breaking demo byte-identity. *)
    val left  = valOf (S.prove S.LK ([p, pq], [q]))
    val right = valOf (S.prove S.LK ([q, qr], [r]))
    val cutful  = S.Cut (q, left, right)
    val seqBefore = S.check S.LK cutful
    val cutfree = S.cutElim S.LK cutful
    val seqAfter  = S.check S.LK cutfree
  in
    line ("  cut-ful derivation:    " ^ S.sequentToString seqBefore);
    line ("      isCutFree = " ^ Bool.toString (S.isCutFree cutful));
    line ("  after cutElim:         " ^ S.sequentToString seqAfter);
    line ("      isCutFree = " ^ Bool.toString (S.isCutFree cutfree));
    line ("  end-sequent preserved: "
          ^ Bool.toString (S.sequentToString seqBefore = S.sequentToString seqAfter))
  end

val () = hdr "Cross-validation: LK provability  <->  isTautology"

val () = List.app
  (fn src =>
     let
       val phi = L.parse src
       val byLK = S.isThm S.LK phi
       val byTT = L.isTautology phi
       val agree = if byLK = byTT then "agree   " else "DISAGREE"
     in
       line ("  " ^ agree ^ " isThm=" ^ Bool.toString byLK
             ^ " tautology=" ^ Bool.toString byTT ^ "    " ^ L.pretty phi)
     end)
  [ "p -> p"
  , "p | ~p"
  , "p & q -> p"
  , "p -> q"
  , "(p <-> q) -> (q <-> p)"
  , "((p -> q) -> p) -> p"
  , "p & ~p" ]

val () = line ""
in () end
