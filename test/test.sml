(* test.sml - TDD suite for sml-sequent.

   Conventions exercised here (see README / sequent.sml for the full account):

   * The deriv datatype stores only rules and premises, never the sequents.
     `check` reconstructs the end-sequent bottom-up using the POSITIONAL
     convention: the principal formula of each rule sits at the HEAD of the
     relevant zone of its premise(s), and contexts are matched as MULTISETS
     (order-insensitive, comparing via Logic.pretty-sorted lists).

   * The calculus is MULTIPLICATIVE: binary rules split context between the
     premises, so leaves shrink to the bare axiom [A] |- [A]. Explicit
     weakening is never produced by `prove`; `check` accepts WeakL/WeakR as
     structural no-ops.

   * Returned sequents are canonical: both zones sorted by Logic.pretty. *)

structure Tests = struct
  open Harness

  structure S = Sequent
  structure L = Logic

  fun V s = L.Var s
  val A = V "A" and B = V "B" and C = V "C"
  val p = V "p" and q = V "q" and r = V "r"
  fun imp a b = L.Imp (a, b)
  fun conj a b = L.And (a, b)
  fun disj a b = L.Or (a, b)
  val nt = L.Not

  (* canonicalise a sequent the way check does, for comparison *)
  fun insSort cmp =
    let fun ins (x, []) = [x]
          | ins (x, y::ys) = if cmp (x, y) then x :: y :: ys else y :: ins (x, ys)
    in List.foldr ins [] end
  fun sortZ xs = insSort (fn (a,b) => L.pretty a <= L.pretty b) xs
  fun canon (g, d) = (sortZ g, sortZ d)
  fun seqEq (s1 : S.sequent) (s2 : S.sequent) =
    let val (g1,d1) = canon s1 and (g2,d2) = canon s2
        fun pl xs = String.concatWith "," (map L.pretty xs)
    in pl g1 = pl g2 andalso pl d1 = pl d2 end

  fun parse s = L.parse s

  fun runAll () =
  let
    (* ----------------------------------------------------- sequentToString / propEq *)
    val () = section "sequentToString and propEq"
    val () = checkString "empty turnstile"
      ("|-", S.sequentToString ([], []))
    val () = checkString "single antecedent"
      ("A |-", S.sequentToString ([A], []))
    val () = checkString "single succedent"
      ("|- A", S.sequentToString ([], [A]))
    val () = checkString "both sides"
      ("A |- B", S.sequentToString ([A], [B]))
    val () = checkString "multi sorted"
      ("A, B |- C", S.sequentToString ([B, A], [C]))
    val () = checkBool "propEq reflexive" (true, S.propEq (imp A B) (imp A B))
    val () = checkBool "propEq distinct"  (false, S.propEq A B)

    (* ----------------------------------------------------- check: leaves *)
    val () = section "check: axioms and constants"
    val () = check "Ax returns A |- A"   (seqEq (S.check S.LK (S.Ax A)) ([A],[A]))
    val () = check "TopR returns |- 1"   (seqEq (S.check S.LK S.TopR) ([], [L.TrueP]))
    val () = check "BotL returns 0 |-"   (seqEq (S.check S.LK S.BotL) ([L.FalseP], []))

    (* ----------------------------------------------------- check: unary rules *)
    val () = section "check: unary rules"
    (* NotR d: premise (a::G, D) -> (G, ~a::D). premise Ax A = (A|-A);
       head of antecedent A becomes ~A on right: conclusion ( |- ~A, A). *)
    val () = check "NotR over Ax A"
      (seqEq (S.check S.LK (S.NotR (S.Ax A))) ([], [nt A, A]))
    (* NotL d: premise (G, a::D) -> (~a::G, D). premise Ax A = (A|-A);
       head of succedent A -> ~A on left: (~A, A |- ). *)
    val () = check "NotL over Ax A"
      (seqEq (S.check S.LK (S.NotL (S.Ax A))) ([nt A, A], []))
    (* AndL d: premise (a::b::G, D) -> (And(a,b)::G, D).
       Need premise with two antecedent heads. Build via Ax then... use a derivation
       whose end-sequent is (A::B::nil |- ...). We can get A,B |- A by WeakL no-op?
       Simpler: premise = check of some deriv giving (A::B |- B). Use AndL on a deriv
       proving B from A,B. Construct: Ax B has B|-B; we need A in antecedent too.
       Use WeakL (no-op) won't add A. Instead build directly through ImpR-free path:
       just test AndL on a manually shaped premise using a Cut-free composite below.
       We test AndL via prove instead; here check a minimal one we CAN build:
       premise must literally evaluate to (A::B::G,...). The only leaf giving two
       antecedent formulas is none. So test AndL through `proves` on prove output. *)

    (* AndR(d1,d2): premise1 (G, a::D), premise2 (G, b::D) same G,D ->
       (G, And(a,b)::D). Build with d1 = Ax A (A|-A) won't share context with Ax B.
       Use d1=Ax A: (A|-A), but we need premise1 succedent head = a, antecedent G.
       For AndR we need both premises to have the SAME context G,D. Take
       G=[A], D=[]; premise1 must be (A |- a, ) and premise2 (A |- b, ).
       We can get (A |- A) = premise with G=[],D=[]? No. Use Ax for shared atom:
       To keep this test buildable, test AndR via prove. *)

    (* OrR d: premise (G, a::b::D) -> (G, Or(a,b)::D).
       Build premise with two succedent heads: NotL(Ax A) gives (~A,A|-) no.
       We get two succedent formulas from NotR(Ax A) = ( |- ~A, A). Then OrR:
       head two succedent formulas ~A,A -> Or(~A,A) :: rest. conclusion
       ( |- Or(~A,A) ). *)
    val () = check "OrR over (|- ~A, A)"
      (seqEq (S.check S.LK (S.OrR (S.NotR (S.Ax A)))) ([], [disj (nt A) A]))

    (* ImpR d: premise (a::G, b::D) -> (G, Imp(a,b)::D).
       premise Ax A = (A |- A): antecedent head A = a, succedent head A = b.
       conclusion ( |- Imp(A,A) ). *)
    val () = check "ImpR over Ax A gives |- A->A"
      (seqEq (S.check S.LK (S.ImpR (S.Ax A))) ([], [imp A A]))

    (* ----------------------------------------------------- check rejects malformed *)
    val () = section "check rejects malformed derivations"
    (* AndR needs a succedent formula in each premise; BotL has none -> Invalid. *)
    val () = checkRaises "AndR with empty-succedent premise"
      (fn () => S.check S.LK (S.AndR (S.BotL, S.Ax B)))
    (* NotR with empty antecedent premise: TopR = (|- 1) has empty antecedent,
       so NotR has no head to make principal -> Invalid. *)
    val () = checkRaises "NotR on empty antecedent"
      (fn () => S.check S.LK (S.NotR S.TopR))
    (* OrR needs two succedent formulas; Ax A has one -> Invalid. *)
    val () = checkRaises "OrR on single succedent"
      (fn () => S.check S.LK (S.OrR (S.Ax A)))
    (* LJ rejects multi-succedent: NotR(Ax A) yields |- ~A, A (two on right) ->
       Invalid under LJ. *)
    val () = checkRaises "LJ rejects multi-succedent"
      (fn () => S.check S.LJ (S.NotR (S.Ax A)))

    (* ----------------------------------------------------- prove / provable LK *)
    val () = section "prove / provable: LK tautologies"
    fun lkProv s = S.provable S.LK ([], [parse s])
    val () = checkBool "p -> p"          (true, lkProv "p -> p")
    val () = checkBool "p | ~p"          (true, lkProv "p | ~p")
    val () = checkBool "contrapositive"  (true, lkProv "(p->q)->(~q->~p)")
    val () = checkBool "Peirce"          (true, lkProv "((p->q)->p)->p")
    val () = checkBool "De Morgan"       (true, lkProv "~(p & q) -> (~p | ~q)")
    val () = checkBool "and elim"        (true, lkProv "p & q -> p")
    val () = checkBool "non-taut p->q"   (false, lkProv "p -> q")
    val () = checkBool "non-taut p"      (false, lkProv "p")

    (* provable LK matches Logic.isTautology over a corpus, BOTH directions *)
    val () = section "LK provable iff Logic.isTautology (corpus)"
    val corpus =
      [ "p -> p", "p | ~p", "p & q -> p", "p -> (q -> p)",
        "((p->q)->p)->p", "~(p & q) -> (~p | ~q)", "(p -> q) -> (~q -> ~p)",
        "p -> q", "p", "p & ~p", "(p <-> q) -> (q <-> p)",
        "(p -> (q -> r)) -> ((p -> q) -> (p -> r))",
        "p | q -> q | p", "~~p -> p", "p -> ~~p" ]
    val () = List.app
      (fn s =>
         let val phi = parse s
             val taut = L.isTautology phi
             val prov = S.provable S.LK ([], [phi])
         in checkBool ("LK " ^ s ^ " (=" ^ Bool.toString taut ^ ")") (taut, prov) end)
      corpus

    (* ----------------------------------------------------- LJ *)
    val () = section "prove / provable: LJ"
    fun ljProv s = S.provable S.LJ ([], [parse s])
    val () = checkBool "LJ p -> p"        (true, ljProv "p -> p")
    val () = checkBool "LJ p & q -> p"    (true, ljProv "p & q -> p")
    val () = checkBool "LJ S combinator"
      (true, ljProv "(p -> (q -> r)) -> ((p -> q) -> (p -> r))")
    val () = checkBool "LJ rejects excluded middle"  (false, ljProv "p | ~p")
    val () = checkBool "LJ rejects Peirce"           (false, ljProv "((p->q)->p)->p")
    val () = checkBool "LJ rejects DNE"              (false, ljProv "~~p -> p")
    (* both classically provable *)
    val () = checkBool "LK proves excluded middle"   (true, lkProv "p | ~p")
    val () = checkBool "LK proves Peirce"            (true, lkProv "((p->q)->p)->p")

    (* ----------------------------------------------------- proves: end-sequent matches *)
    val () = section "prove output checks to the goal"
    val () = check "prove p->p output checks"
      (case S.prove S.LK ([], [imp p p]) of
          SOME d => seqEq (S.check S.LK d) ([], [imp p p])
        | NONE => false)
    val () = check "proves wrapper agrees"
      (case S.prove S.LK ([], [imp p p]) of
          SOME d => S.proves S.LK d ([], [imp p p])
        | NONE => false)

    (* ----------------------------------------------------- isCutFree *)
    val () = section "isCutFree"
    val () = check "Ax is cut-free"   (S.isCutFree (S.Ax A))
    val () = check "Cut is not cut-free"
      (not (S.isCutFree (S.Cut (A, S.Ax A, S.Ax A))))
    val () = check "prove output is cut-free"
      (List.all
         (fn s => case S.prove S.LK ([], [parse s]) of
                     SOME d => S.isCutFree d
                   | NONE => false)
         [ "p -> p", "p | ~p", "((p->q)->p)->p", "p & q -> p" ])

    (* ----------------------------------------------------- cut elimination *)
    val () = section "cutElim"
    (* Build a cut: prove p->r from p->q and q->r via a cut on q.
       We construct derivations for the two premises with prove, then Cut on the
       shared formula and wrap to the target. Simplest: cut on a formula and check
       the end-sequent is preserved by cutElim and the result is cut-free. *)

    (* Cut(A, d1, d2): d1 proves (G |- A, D), d2 proves (A::G' |- D').
       Take d1 = Ax A : (A |- A) so G=[], D=[], cut formula A on right.
       d2 = Ax A : (A |- A) so G'=[], D'=[A], A at antecedent head.
       conclusion (G,G' |- D,D') = (A |- A). cutElim should give cut-free deriv
       of (A |- A). *)
    val cut1 = S.Cut (A, S.Ax A, S.Ax A)
    val () = check "cut1 checks to A |- A"
      (seqEq (S.check S.LK cut1) ([A],[A]))
    val () = check "cutElim cut1 same end-sequent"
      (seqEq (S.check S.LK (S.cutElim S.LK cut1)) ([A],[A]))
    val () = check "cutElim cut1 is cut-free"
      (S.isCutFree (S.cutElim S.LK cut1))

    (* A principal cut on a conjunction: d1 proves (A, B |- And(A,B)) via AndR,
       d2 proves (And(A,B) |- A) via AndL. Cut on And(A,B). *)
    (* d1: AndR(Ax A, Ax B) requires shared context; contexts [A] vs [B] differ,
       so instead use multiplicative AndR which SPLITS: we cannot hand-build that
       trivially. Use prove to get the premises. *)
    val SOME dAndComm =
      S.prove S.LK ([conj A B], [conj B A])   (* A&B |- B&A *)
    val () = check "A&B |- B&A provable" true
    val () = check "its proof cut-free" (S.isCutFree dAndComm)
    val () = check "cutElim identity on cut-free keeps end-sequent"
      (seqEq (S.check S.LK (S.cutElim S.LK dAndComm)) ([conj A B],[conj B A]))

    (* Build a genuine multi-step cut and eliminate it. Cut on q to chain
       p->q and q->r into p |- r. Premises via prove:
         d1 proves (p, p->q |- q)   [from p and p->q derive q]
         d2 proves (q, q->r |- r)   [from q and q->r derive r]
       Cut(q, d1, d2) : (p, p->q, q->r |- r). *)
    val SOME dMp1 = S.prove S.LK ([p, imp p q], [q])
    val SOME dMp2 = S.prove S.LK ([q, imp q r], [r])
    val cutChain = S.Cut (q, dMp1, dMp2)
    val chainSeq = S.check S.LK cutChain
    val () = check "cut chain checks (p, p->q, q->r |- r)"
      (seqEq chainSeq ([p, imp p q, imp q r], [r]))
    val cutChainElim = S.cutElim S.LK cutChain
    val () = check "cutElim chain preserves end-sequent"
      (seqEq (S.check S.LK cutChainElim) chainSeq)
    val () = check "cutElim chain is cut-free" (S.isCutFree cutChainElim)

    (* ----------------------------------------------------- proveThm / isThm *)
    val () = section "proveThm / isThm"
    val () = checkBool "isThm LK Peirce"        (true, S.isThm S.LK (parse "((p->q)->p)->p"))
    val () = checkBool "isThm LJ Peirce"        (false, S.isThm S.LJ (parse "((p->q)->p)->p"))
    val () = checkBool "isThm LK excluded mid"  (true, S.isThm S.LK (parse "p | ~p"))
    val () = checkBool "isThm LJ excluded mid"  (false, S.isThm S.LJ (parse "p | ~p"))
    val () = checkBool "isThm LJ p->p"          (true, S.isThm S.LJ (parse "p -> p"))
    val () = check "proveThm produces checkable proof"
      (case S.proveThm S.LK (parse "p -> p") of
          SOME d => seqEq (S.check S.LK d) ([], [imp p p])
        | NONE => false)
    (* isThm LK = isTautology on the corpus theorems *)
    val () = List.app
      (fn s => checkBool ("isThm LK = isTautology " ^ s)
                 (L.isTautology (parse s), S.isThm S.LK (parse s)))
      corpus

    (* ----------------------------------------------------- regressions *)
    val () = section "formulas that only print alike are different"
    val () = checkBool "propEq (atom 0) FalseP"   (false, S.propEq (V "0") L.FalseP)
    val () = checkBool "propEq (atom p&q) (p & q)" (false, S.propEq (V "p & q") (conj p q))
    val () = checkBool "LK atom 0 |-"             (false, S.provable S.LK ([V "0"], []))
    val () = checkBool "LK |- atom 1"             (false, S.isThm S.LK (V "1"))
    val () = checkBool "LJ |- atom 1"             (false, S.isThm S.LJ (V "1"))
    val () = checkBool "LK 0 |-"                  (true, S.provable S.LK ([L.FalseP], []))
    val () = checkBool "LK atom 0 |- atom 0"      (true, S.provable S.LK ([V "0"], [V "0"]))
    val () = checkBool "proves: Ax (atom 1) is not Ax 1"
      (false, S.proves S.LK (S.Ax (V "1")) ([L.TrueP], [L.TrueP]))

    val () = section "cutElim where only a non-positional reading checks"
    (* `elim` could not read the inner cut positionally and raised. *)
    val f = disj p (imp p q)
    val fCut = S.Cut (f, valOf (S.prove S.LK ([], [f])), S.Ax f)
    val () = check "the cut checks" (seqEq (S.check S.LK fCut) ([], [f]))
    val () = check "cutElim gives a cut-free proof of the same sequent"
      (let val d = S.cutElim S.LK fCut
       in S.isCutFree d andalso S.proves S.LK d ([], [f]) end)
    val () = checkRaises "cutElim still rejects a derivation that does not check"
      (fn () => S.cutElim S.LK (S.Cut (A, S.Ax B, S.Ax A)))

    val () = section "LJ is complete"
    fun ljSeq name (g, d) expected =
      let val s = (map parse g, map parse d)
      in case S.prove S.LJ s of
             NONE => checkBool name (expected, false)
           | SOME pf =>
               ( checkBool name (expected, true)
               ; check (name ^ ": cut-free, and proves the goal in LJ and LK")
                   (S.isCutFree pf andalso S.proves S.LJ pf s
                    andalso S.proves S.LK pf s) )
      end
    (* NotL with a goal formula weakened in *)
    val () = ljSeq "LJ |- ~p -> p -> q" ([], ["~p -> p -> q"]) true
    val () = ljSeq "LJ p, ~p |- q & r"  (["p", "~p"], ["q & r"]) true
    (* disjunction on the right *)
    val () = ljSeq "LJ |- p -> p | q"   ([], ["p -> p | q"]) true
    val () = ljSeq "LJ |- q -> p | q"   ([], ["q -> p | q"]) true
    val () = ljSeq "LJ p | q |- q | p"  (["p | q"], ["q | p"]) true
    val () = ljSeq "LJ p |- q | r"      (["p"], ["q | r"]) false
    val () = ljSeq "LJ ~p | ~q |- ~(p & q)" (["~p | ~q"], ["~(p & q)"]) true
    val () = ljSeq "LJ ~(p & q) |- ~p | ~q" (["~(p & q)"], ["~p | ~q"]) false
    (* biconditional on the left *)
    val () = ljSeq "LJ p <-> q, p |- q" (["p <-> q", "p"], ["q"]) true
    val () = ljSeq "LJ p <-> q, q |- p" (["p <-> q", "q"], ["p"]) true
    val () = ljSeq "LJ |- (p <-> q) -> (q <-> p)" ([], ["(p <-> q) -> (q <-> p)"]) true
    val () = ljSeq "LJ |- ~(p <-> ~p)"  ([], ["~(p <-> ~p)"]) true
    val () = ljSeq "LJ p <-> q |- p"    (["p <-> q"], ["p"]) false
    (* a hypothesis needed twice *)
    val () = ljSeq "LJ ~(~~p -> p) |-"  (["~(~~p -> p)"], []) true
    val () = ljSeq "LJ |- ~~(p | ~p)"   ([], ["~~(p | ~p)"]) true
    val () = ljSeq "LJ |- ~~(Peirce)"   ([], ["~~(((p -> q) -> p) -> p)"]) true
    val () = ljSeq "LJ |- ((p | (p -> q)) -> q) -> q"
      ([], ["((p | (p -> q)) -> q) -> q"]) true
    val () = ljSeq "LJ |- ~~p -> p"     ([], ["~~p -> p"]) false
    (* by Glivenko, ~~phi is an LJ theorem exactly when phi is a tautology *)
    val () = List.app
      (fn s => checkBool ("Glivenko " ^ s)
                 (L.isTautology (parse s), S.isThm S.LJ (nt (nt (parse s)))))
      corpus

    val () = section "check: LJ rules with a weakened premise"
    fun weakR (x, d) = S.WeakR (S.Cut (x, d, S.Ax x))     (* x at the head *)
    fun weakRt (x, d) = S.WeakR (S.Cut (x, S.Ax x, d))    (* x at the end  *)
    val () = check "LJ A |- A | B from A |- A"
      (seqEq (S.check S.LJ (S.OrR (weakRt (B, S.Ax A)))) ([A], [disj A B]))
    val () = check "LJ B |- A | B from B |- B"
      (seqEq (S.check S.LJ (S.OrR (weakR (A, S.Ax B)))) ([B], [disj A B]))
    val () = checkRaises "LJ OrR over a two-formula premise"
      (fn () => S.check S.LJ (S.OrR (S.NotR (S.Ax A))))
    val () = checkRaises "LJ OrR over a weakened two-formula premise"
      (fn () => S.check S.LJ (S.OrR (weakR (B, S.NotR (S.Ax A)))))
    val () = checkRaises "LJ weakening alone gives no second formula"
      (fn () => S.check S.LJ (weakR (B, S.Ax A)))

    val () = section "cutElim: LJ"
    fun ljCut name d =
      let val want = S.check S.LJ d
          val r = S.cutElim S.LJ d
      in check name (S.isCutFree r andalso S.proves S.LJ r want) end
    val () = ljCut "LJ p |- ~p -> q"
      (S.Cut (L.TrueP, S.TopR,
         S.WeakL (S.Cut (L.TrueP, S.Ax L.TrueP,
           S.ImpR (S.WeakR (S.Cut (q, S.NotL (S.Ax p), S.Ax q)))))))
    val () = ljCut "LJ cut on a disjunction"
      (S.Cut (disj p q, valOf (S.prove S.LJ ([p], [disj p q])),
                        valOf (S.prove S.LJ ([disj p q], [disj q p]))))
    val () = ljCut "LJ cut on a biconditional"
      (S.Cut (L.Iff (p, q), valOf (S.prove S.LJ ([L.Iff (q, p)], [L.Iff (p, q)])),
                            valOf (S.prove S.LJ ([L.Iff (p, q), p], [q]))))

    val () = section "check returns the goal that was proved"
    (* `check` could rebuild another sequent from the proof, with the operands of
       a connective exchanged or formulas swapped between them. *)
    fun checksTo name (g, d) =
      List.app
        (fn (sys, tag) =>
           case S.prove sys (g, d) of
               NONE => check (tag ^ name ^ ": provable") (sys = S.LJ)
             | SOME pf =>
                 check (tag ^ name)
                   (seqEq (S.check sys pf) (g, d) andalso S.isCutFree pf
                    andalso S.proves sys pf (g, d)
                    andalso seqEq (S.check sys (S.cutElim sys pf)) (g, d)))
        [(S.LK, "LK "), (S.LJ, "LJ ")]
    val () = List.app
      (fn s => let val phi = parse s
               in if L.isTautology phi then checksTo ("|- " ^ s) ([], [phi]) else () end)
      (corpus @ [ "p | (p -> q)", "~q -> (q <-> q)", "p | q -> p | q", "p & q -> p & q"
                , "(p & q) & r -> p & (q & r)", "(p | q) | r -> p | (q | r)"
                , "~(p | q) -> ~p & ~q", "(p <-> q) -> (p -> q) & (q -> p)" ])
    val () = checksTo "q, p & r, q | r |- r & p, q" ([q, conj p r, disj q r], [conj r p, q])
    val () = checksTo "repeated formulas"
      ([p, conj q r, p, conj q r, imp p q], [conj q p])
    val () = checksTo "p, q -> r, r | q |- r" ([p, imp q r, disj r q], [r])
    (* a rule applied to a searched proof reads the formulas in the goal's order *)
    val () = check "OrR over a proof of |- p, p -> q"
      (seqEq (S.check S.LK (S.OrR (valOf (S.prove S.LK ([], [p, imp p q])))))
             ([], [disj p (imp p q)]))
    val () = check "AndL over a proof of p, q -> r, q |- r & p"
      (seqEq (S.check S.LJ (S.AndL (valOf (S.prove S.LJ ([p, imp q r, q], [conj r p])))))
             ([conj p (imp q r), q], [conj r p]))

    val () = section "check: exchange"
    fun exchL (x, d) = S.WeakL (S.Cut (x, S.WeakL (S.Ax x), d))
    fun exchR (x, d) = S.WeakR (S.Cut (x, d, S.WeakR (S.Ax x)))
    fun weakLt (x, d) = S.WeakL (S.Cut (x, d, S.Ax x))    (* x at the end *)
    val pq = weakLt (q, S.Ax p)                           (* p, q |- p *)
    val () = check "AndL without it"
      (seqEq (S.check S.LJ (S.AndL pq)) ([conj p q], [p]))
    val () = check "AndL after moving q to the head"
      (seqEq (S.check S.LJ (S.AndL (exchL (q, pq)))) ([conj q p], [p]))
    val () = check "OrR after moving A to the head"
      (seqEq (S.check S.LK (S.OrR (exchR (A, S.NotR (S.Ax A))))) ([], [disj A (nt A)]))
    val () = check "it is not a cut" (S.isCutFree (exchL (q, pq)))
    val () = checkRaises "the formula must be there"
      (fn () => S.check S.LK (exchL (r, pq)))
    val () = checkBool "proves: the formula must be there"
      (false, S.proves S.LK (exchL (r, pq)) ([p, q], [p]))

    val () = section "cutElim past its step cap"
    fun chain (0, d) = d
      | chain (n, d) = chain (n - 1, S.Cut (A, S.Ax A, d))
    val () = check "100001 cuts"
      (let val d = S.cutElim S.LK (chain (100001, S.Ax A))
       in S.isCutFree d andalso seqEq (S.check S.LK d) ([A], [A]) end
       handle _ => false)

    val () = section "LJ proofs with many exchanges"
    (* the check of such a proof used to read every subproof again at every node *)
    val atoms = List.tabulate (120, fn i => L.Var ("a" ^ Int.toString i))
    fun conjs [a] = a
      | conjs (a :: rest) = conj a (conjs rest)
      | conjs [] = L.TrueP
    val () = checksTo "a conjunction of 120 atoms, reversed"
      ([conjs atoms], [conjs (List.rev atoms)])
    val () = checksTo "a chain of 60 implications"
      (List.take (atoms, 1) @ ListPair.map (fn (a, b) => imp a b)
         (List.take (atoms, 60), List.drop (atoms, 1)),
       [List.nth (atoms, 60)])
    (* the one-formula rule holds at every node, not only at the end *)
    val () = checkRaises "two succedent formulas inside an LJ proof"
      (fn () => S.check S.LJ
         (S.NotL (S.OrR (S.WeakR (S.Cut (q, S.WeakR (S.Cut (p, S.NotR (S.Ax r), S.Ax p)), S.Ax q))))))
  in
    Harness.run ()
  end

  val run = runAll
end
