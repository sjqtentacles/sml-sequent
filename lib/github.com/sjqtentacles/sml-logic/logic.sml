(* logic.sml - propositional logic toolkit.

   The parser is a hand-rolled recursive-descent parser over a small token
   stream (no external dependency).  Grammar, loosest to tightest:

       iff  ::= imp ( IFF iff )?                      right assoc
       imp  ::= orE ( (IMP | REVIMP) imp )?           right assoc
       orE  ::= xorE ( OR xorE )*                     left assoc
       xorE ::= andE ( XOR andE )*                    left assoc
       andE ::= notE ( AND notE )*                    left assoc
       notE ::= NOT notE | atom
       atom ::= var | '"' quoted var '"' | TRUE | FALSE | '(' iff ')'

   `a XOR b` is sugar for `Not (Iff (a, b))` and `a REVIMP b` for
   `Imp (b, a)`; the datatype has no constructor for either.

   Normal forms go through NNF (eliminate ->, <->, push ! to variables), then
   distribute for CNF / DNF.  The clause-set forms (`cnfClauses`, `dnfTerms`)
   and the definitional CNF (`tseitin`, `tseitinPG`) follow the textbook
   constructions: G. S. Tseitin, "On the complexity of derivation in
   propositional calculus" (1968); D. A. Plaisted and S. Greenbaum, "A
   structure-preserving clause form translation", J. Symbolic Computation 2
   (1986) 293-304. *)

structure Logic :> LOGIC =
struct
  datatype prop =
      Var of string
    | Not of prop
    | And of prop * prop
    | Or  of prop * prop
    | Imp of prop * prop
    | Iff of prop * prop
    | TrueP
    | FalseP

  exception Parse of string

  (* ---------------------------------------------------------------- *)
  (* tokenizer                                                         *)

  datatype 'a result = Ok of 'a | Error of {pos : int, msg : string}

  (* internal: a parse error with the 0-based byte offset it was found at *)
  exception ParseAt of int * string

  datatype tok =
      TVar of string | TNot | TAnd | TOr | TXor | TImp | TRevImp | TIff
    | TLP | TRP | TTrue | TFalse

  fun isIdStart c = Char.isAlpha c orelse c = #"_"
  fun isIdChar  c = Char.isAlphaNum c orelse c = #"_"

  (* tokens paired with the byte offset of their first character.  The
     multi-byte cases are the UTF-8 encodings of U+00AC (not), U+2227 (and),
     U+2228 (or), U+2295 (xor), U+2192 / U+21D2 (implies), U+2190 (reverse
     implies), U+2194 / U+21D4 (iff), U+22A4 (top) and U+22A5 (bottom). *)
  fun tokenize s =
    let
      fun takeId (acc, c :: cs, n) =
            if isIdChar c then takeId (c :: acc, cs, n + 1)
            else (String.implode (List.rev acc), c :: cs, n)
        | takeId (acc, [], n) = (String.implode (List.rev acc), [], n)
      (* the rest of a quoted name; \ escapes only itself and the quote.
         `i` is the offset of the next character, `q` of the opening quote. *)
      fun takeQuoted (_, acc, #"\"" :: cs, i) = (String.implode (List.rev acc), cs, i + 1)
        | takeQuoted (q, acc, #"\\" :: c :: cs, i) =
            if c = #"\"" orelse c = #"\\" then takeQuoted (q, c :: acc, cs, i + 2)
            else raise ParseAt (i, "bad escape in quoted name")
        | takeQuoted (q, _, [#"\\"], _) = raise ParseAt (q, "unterminated quoted name")
        | takeQuoted (q, acc, c :: cs, i) = takeQuoted (q, c :: acc, cs, i + 1)
        | takeQuoted (q, _, [], _) = raise ParseAt (q, "unterminated quoted name")
      fun lex (acc, [], _) = List.rev acc
        | lex (acc, c :: rest, i) =
            if Char.isSpace c then lex (acc, rest, i + 1)
            else
              let
                fun one t = lex ((t, i) :: acc, rest, i + 1)
                fun more (t, r, n) = lex ((t, i) :: acc, r, i + n)
                fun bad () = raise ParseAt (i, "unexpected character: " ^ String.str c)
              in
                case c of
                  #"(" => one TLP
                | #")" => one TRP
                | #"&" => (case rest of #"&" :: r => more (TAnd, r, 2) | _ => one TAnd)
                | #"|" => (case rest of #"|" :: r => more (TOr, r, 2) | _ => one TOr)
                | #"!" => one TNot
                | #"~" => one TNot
                | #"^" => one TXor
                | #"-" => (case rest of
                             #">" :: r => more (TImp, r, 2)
                           | _ => raise ParseAt (i, "expected '>' after '-'"))
                | #"=" => (case rest of
                             #">" :: r => more (TImp, r, 2)
                           | _ => raise ParseAt (i, "expected '>' after '='"))
                | #"<" => (case rest of
                             #"-" :: #">" :: r => more (TIff, r, 3)
                           | #"=" :: #">" :: r => more (TIff, r, 3)
                           | #"-" :: r => more (TRevImp, r, 2)
                           | _ => raise ParseAt (i, "expected '<->' or '<=>'"))
                | #"\"" =>
                    let val (name, r, j) = takeQuoted (i, [], rest, i + 1)
                    in lex ((TVar name, i) :: acc, r, j) end
                | #"1" => one TTrue
                | #"0" => one TFalse
                | #"\194" => (case rest of
                                #"\172" :: r => more (TNot, r, 2)
                              | _ => bad ())
                | #"\226" => (case rest of
                                #"\136" :: #"\167" :: r => more (TAnd, r, 3)
                              | #"\136" :: #"\168" :: r => more (TOr, r, 3)
                              | #"\138" :: #"\149" :: r => more (TXor, r, 3)
                              | #"\134" :: #"\146" :: r => more (TImp, r, 3)
                              | #"\135" :: #"\146" :: r => more (TImp, r, 3)
                              | #"\134" :: #"\144" :: r => more (TRevImp, r, 3)
                              | #"\134" :: #"\148" :: r => more (TIff, r, 3)
                              | #"\135" :: #"\148" :: r => more (TIff, r, 3)
                              | #"\138" :: #"\164" :: r => more (TTrue, r, 3)
                              | #"\138" :: #"\165" :: r => more (TFalse, r, 3)
                              | _ => bad ())
                | _ =>
                    if isIdStart c then
                      let val (name, r, n) = takeId ([], c :: rest, 0)
                      in more (case name of
                                 "true"  => TTrue
                               | "false" => TFalse
                               | _ => TVar name, r, n)
                      end
                    else bad ()
              end
    in lex ([], String.explode s, 0) end

  (* ---------------------------------------------------------------- *)
  (* recursive descent                                                 *)

  fun parseAt s =
    let
      val toks = tokenize s
      val eoi = String.size s
      fun posOf ((_, i) :: _) = i
        | posOf [] = eoi

      fun pIff ts =
        let val (a, ts) = pImp ts
        in case ts of
             (TIff, _) :: ts' => let val (b, ts2) = pIff ts' in (Iff (a, b), ts2) end
           | _ => (a, ts)
        end
      and pImp ts =
        let val (a, ts) = pOr ts
        in case ts of
             (TImp, _) :: ts' => let val (b, ts2) = pImp ts' in (Imp (a, b), ts2) end
           | (TRevImp, _) :: ts' => let val (b, ts2) = pImp ts' in (Imp (b, a), ts2) end
           | _ => (a, ts)
        end
      and pOr ts =
        let
          val (a, ts) = pXor ts
          fun loop (acc, (TOr, _) :: ts') =
                let val (b, ts2) = pXor ts' in loop (Or (acc, b), ts2) end
            | loop (acc, ts') = (acc, ts')
        in loop (a, ts) end
      and pXor ts =
        let
          val (a, ts) = pAnd ts
          fun loop (acc, (TXor, _) :: ts') =
                let val (b, ts2) = pAnd ts' in loop (Not (Iff (acc, b)), ts2) end
            | loop (acc, ts') = (acc, ts')
        in loop (a, ts) end
      and pAnd ts =
        let
          val (a, ts) = pNot ts
          fun loop (acc, (TAnd, _) :: ts') =
                let val (b, ts2) = pNot ts' in loop (And (acc, b), ts2) end
            | loop (acc, ts') = (acc, ts')
        in loop (a, ts) end
      and pNot ((TNot, _) :: ts) = let val (a, ts') = pNot ts in (Not a, ts') end
        | pNot ts = pAtom ts
      and pAtom ((TVar v, _) :: ts) = (Var v, ts)
        | pAtom ((TTrue, _) :: ts)  = (TrueP, ts)
        | pAtom ((TFalse, _) :: ts) = (FalseP, ts)
        | pAtom ((TLP, _) :: ts) =
            let val (a, ts') = pIff ts
            in case ts' of
                 (TRP, _) :: ts2 => (a, ts2)
               | _ => raise ParseAt (posOf ts', "expected ')'")
            end
        | pAtom [] = raise ParseAt (eoi, "unexpected end of input")
        | pAtom ts = raise ParseAt (posOf ts, "expected an atom")

      val (p, rest) = pIff toks
    in
      case rest of [] => p | _ => raise ParseAt (posOf rest, "trailing tokens")
    end

  fun parse s = parseAt s handle ParseAt (_, msg) => raise Parse msg

  fun parseResult s =
    Ok (parseAt s) handle ParseAt (pos, msg) => Error {pos = pos, msg = msg}

  (* ---------------------------------------------------------------- *)
  (* pretty-printer (minimal parentheses)                              *)

  fun validName s =
    s <> "" andalso isIdStart (String.sub (s, 0))
    andalso List.all isIdChar (String.explode s)
    andalso s <> "true" andalso s <> "false"

  (* a name `parse` would not read back as this variable is quoted *)
  fun prettyName s =
    let
      fun esc #"\"" = "\\\""
        | esc #"\\" = "\\\\"
        | esc c = String.str c
    in if validName s then s else "\"" ^ String.translate esc s ^ "\"" end

  (* a name for LaTeX math mode: identifiers keep their letters with `_`
     escaped; anything else goes in \text{...} (amsmath) with the specials
     escaped.  `<`, `>` and `|` are written as commands because the default
     OT1 text fonts have other glyphs in their slots; `"` is left alone (it
     prints as a closing double quote there, and \textquotedbl does not
     exist in OT1).  The empty name would print as nothing, so it is shown
     as an empty pair of quotes. *)
  fun latexName s =
    let
      fun esc #"\\" = "\\textbackslash{}"
        | esc #"~" = "\\textasciitilde{}"
        | esc #"^" = "\\textasciicircum{}"
        | esc #"<" = "\\textless{}"
        | esc #">" = "\\textgreater{}"
        | esc #"|" = "\\textbar{}"
        | esc c =
            if Char.contains "{}$&#_%" c then "\\" ^ String.str c
            else String.str c
    in
      if validName s then String.translate (fn #"_" => "\\_" | c => String.str c) s
      else if s = "" then "\\text{``''}"
      else "\\text{" ^ String.translate esc s ^ "}"
    end

  datatype style = Ascii | Unicode | Latex

  fun prettyWith {style} p =
    let
      val (sNot, sAnd, sOr, sImp, sIff, sTop, sBot, name) =
        case style of
          Ascii => ("!", "&", "|", "->", "<->", "1", "0", prettyName)
        | Unicode => ("\194\172", "\226\136\167", "\226\136\168", "\226\134\146",
                      "\226\134\148", "\226\138\164", "\226\138\165", prettyName)
        | Latex => ("\\lnot ", "\\land", "\\lor", "\\to", "\\leftrightarrow",
                    "\\top", "\\bot", latexName)
      (* returns (text, precedence): 1 Iff, 2 Imp, 3 Or, 4 And, 5 Not, 6 atom *)
      fun bin (a, b, opS, lvl, rightAssoc) =
        let
          val (sa, pa) = go a
          val (sb, pb) = go b
          val la = if pa < lvl orelse (pa = lvl andalso rightAssoc)
                   then "(" ^ sa ^ ")" else sa
          val rb = if pb < lvl orelse (pb = lvl andalso not rightAssoc)
                   then "(" ^ sb ^ ")" else sb
        in (la ^ " " ^ opS ^ " " ^ rb, lvl) end
      and go TrueP = (sTop, 6)
        | go FalseP = (sBot, 6)
        | go (Var s) = (name s, 6)
        | go (Not q) =
            let val (s, pc) = go q
            in (if pc < 5 then sNot ^ "(" ^ s ^ ")" else sNot ^ s, 5) end
        | go (And (a, b)) = bin (a, b, sAnd, 4, false)
        | go (Or (a, b))  = bin (a, b, sOr, 3, false)
        | go (Imp (a, b)) = bin (a, b, sImp, 2, true)
        | go (Iff (a, b)) = bin (a, b, sIff, 1, true)
    in #1 (go p) end

  val pretty = prettyWith {style = Ascii}

  (* ---------------------------------------------------------------- *)
  (* sorting                                                           *)

  (* bottom-up merge sort, stable; with `drop`, of elements that are EQUAL
     by `cmp` only the first is kept *)
  fun mergeSort drop cmp xs =
    let
      fun merge ([], ys, acc) = List.revAppend (acc, ys)
        | merge (xs, [], acc) = List.revAppend (acc, xs)
        | merge (x :: xs, y :: ys, acc) =
            (case cmp (x, y) of
               LESS => merge (xs, y :: ys, x :: acc)
             | EQUAL => if drop then merge (x :: xs, ys, acc)
                        else merge (xs, y :: ys, x :: acc)
             | GREATER => merge (x :: xs, ys, y :: acc))
      fun pairs (a :: b :: rest, acc) = pairs (rest, merge (a, b, []) :: acc)
        | pairs ([a], acc) = List.rev (a :: acc)
        | pairs ([], acc) = List.rev acc
      fun all [] = []
        | all [l] = l
        | all ls = all (pairs (ls, []))
    in all (List.map (fn x => [x]) xs) end

  fun sortUnique cmp xs = mergeSort true cmp xs
  fun sortStable cmp xs = mergeSort false cmp xs

  (* ---------------------------------------------------------------- *)
  (* variables (sorted, unique)                                        *)

  (* every occurrence is collected through a work list and the lot is sorted
     once: O(n log n) comparisons for n occurrences, whatever the order of
     the names, and no recursion on the formula *)
  fun vars p =
    let
      fun go ([], acc) = acc
        | go (q :: rest, acc) =
            (case q of
               Var s => go (rest, s :: acc)
             | Not a => go (a :: rest, acc)
             | And (a, b) => go (a :: b :: rest, acc)
             | Or (a, b) => go (a :: b :: rest, acc)
             | Imp (a, b) => go (a :: b :: rest, acc)
             | Iff (a, b) => go (a :: b :: rest, acc)
             | _ => go (rest, acc))
    in sortUnique String.compare (go ([p], [])) end

  (* position of `s` in a sorted vector of names, counted from 1 *)
  fun indexIn names s =
    let
      fun go (lo, hi) =
        if lo >= hi then raise Fail "Logic.indexIn: unknown name"
        else
          let val mid = (lo + hi) div 2
          in case String.compare (s, Vector.sub (names, mid)) of
               EQUAL => mid + 1
             | LESS => go (lo, mid)
             | GREATER => go (mid + 1, hi)
          end
    in go (0, Vector.length names) end

  (* ---------------------------------------------------------------- *)
  (* evaluation                                                        *)

  fun eval env =
    let
      fun go TrueP = true
        | go FalseP = false
        | go (Var s) = env s
        | go (Not a) = not (go a)
        | go (And (a, b)) = go a andalso go b
        | go (Or (a, b)) = go a orelse go b
        | go (Imp (a, b)) = (not (go a)) orelse go b
        | go (Iff (a, b)) = (go a = go b)
    in go end

  (* environment from an assignment list, default false for unlisted vars *)
  fun envOf assign s =
    case List.find (fn (k, _) => k = s) assign of
      SOME (_, b) => b
    | NONE => false

  (* ---------------------------------------------------------------- *)
  (* truth tables / decision procedures                                *)

  (* all 2^k assignments, from all-false to all-true; the last variable varies
     fastest *)
  fun allAssignments [] = [[]]
    | allAssignments (n :: ns) =
        let val rest = allAssignments ns
        in List.map (fn row => (n, false) :: row) rest
           @ List.map (fn row => (n, true) :: row) rest
        end

  (* does some assignment satisfy `pred`? Tries them one at a time, in the same
     order, and stops at the first; never counts or lists all 2^k. (`pred` gets
     the bindings in reverse order, which `envOf` does not mind.) *)
  fun existsAssignment names pred =
    let
      fun go ([], row) = pred row
        | go (n :: ns, row) =
            go (ns, (n, false) :: row) orelse go (ns, (n, true) :: row)
    in go (names, []) end

  fun truthTable p =
    let val names = vars p
    in List.map (fn row => (row, eval (envOf row) p)) (allAssignments names) end

  fun isSatisfiable p =
    existsAssignment (vars p) (fn row => eval (envOf row) p)
  fun isContradiction p = not (isSatisfiable p)
  fun isTautology p = isContradiction (Not p)

  fun equiv p q =
    let
      val names = List.foldl
                    (fn (x, a) => if List.exists (fn z => z = x) a then a else a @ [x])
                    [] (vars p @ vars q)
    in
      not (existsAssignment names
             (fn row => eval (envOf row) p <> eval (envOf row) q))
    end

  (* ---------------------------------------------------------------- *)
  (* normal forms                                                      *)

  (* NNF with `<->` expanded as a disjunction of conjunctions, or, for
     `conjIff`, as a conjunction of disjunctions. toCNF needs the latter:
     distributing over the former squares the clause count at each nesting. *)
  fun nnfWith conjIff p =
    let
      fun nnf TrueP = TrueP
        | nnf FalseP = FalseP
        | nnf (Var s) = Var s
        | nnf (Not q) = nnfNot q
        | nnf (And (a, b)) = And (nnf a, nnf b)
        | nnf (Or (a, b)) = Or (nnf a, nnf b)
        | nnf (Imp (a, b)) = Or (nnfNot a, nnf b)
        | nnf (Iff (a, b)) =
            if conjIff then And (Or (nnfNot a, nnf b), Or (nnf a, nnfNot b))
            else Or (And (nnf a, nnf b), And (nnfNot a, nnfNot b))
      and nnfNot TrueP = FalseP
        | nnfNot FalseP = TrueP
        | nnfNot (Var s) = Not (Var s)
        | nnfNot (Not q) = nnf q
        | nnfNot (And (a, b)) = Or (nnfNot a, nnfNot b)
        | nnfNot (Or (a, b)) = And (nnfNot a, nnfNot b)
        | nnfNot (Imp (a, b)) = And (nnf a, nnfNot b)
        | nnfNot (Iff (a, b)) =
            if conjIff then And (Or (nnf a, nnf b), Or (nnfNot a, nnfNot b))
            else Or (And (nnf a, nnfNot b), And (nnfNot a, nnf b))
    in nnf p end

  val toNNF = nnfWith false

  fun toCNF p =
    let
      fun dist (And (a1, a2), b) = And (dist (a1, b), dist (a2, b))
        | dist (a, And (b1, b2)) = And (dist (a, b1), dist (a, b2))
        | dist (a, b) = Or (a, b)
      fun go (And (a, b)) = And (go a, go b)
        | go (Or (a, b)) = dist (go a, go b)
        | go q = q
    in go (nnfWith true p) end

  fun toDNF p =
    let
      fun dist (Or (a1, a2), b) = Or (dist (a1, b), dist (a2, b))
        | dist (a, Or (b1, b2)) = Or (dist (a, b1), dist (a, b2))
        | dist (a, b) = And (a, b)
      fun go (Or (a, b)) = Or (go a, go b)
        | go (And (a, b)) = dist (go a, go b)
        | go q = q
    in go (toNNF p) end

  (* ---------------------------------------------------------------- *)
  (* models                                                            *)

  val envOfList = envOf

  (* the first assignment, in truth-table order, that satisfies `pred`; the
     bindings are handed over and returned in `names` order *)
  fun findAssignment names pred =
    let
      fun go ([], row) =
            let val r = List.rev row in if pred r then SOME r else NONE end
        | go (n :: ns, row) =
            (case go (ns, (n, false) :: row) of
               NONE => go (ns, (n, true) :: row)
             | found => found)
    in go (names, []) end

  (* fold over every assignment in truth-table order, one row at a time *)
  fun foldAssignments names f init =
    let
      fun go ([], row, acc) = f (List.rev row, acc)
        | go (n :: ns, row, acc) =
            go (ns, (n, true) :: row, go (ns, (n, false) :: row, acc))
    in go (names, [], init) end

  fun findModel p = findAssignment (vars p) (fn row => eval (envOf row) p)
  fun counterexample p =
    findAssignment (vars p) (fn row => not (eval (envOf row) p))

  fun models p =
    List.rev (foldAssignments (vars p)
                (fn (row, acc) => if eval (envOf row) p then row :: acc else acc)
                [])

  fun countModels p =
    foldAssignments (vars p)
      (fn (row, n) => if eval (envOf row) p then n + 1 else n) 0

  fun entails premises q =
    isContradiction (List.foldr (fn (p, acc) => And (p, acc)) (Not q) premises)

  (* ---------------------------------------------------------------- *)
  (* structure                                                         *)

  fun fold {var, neg, conj, disj, imp, iff, top, bot} =
    let
      fun go TrueP = top
        | go FalseP = bot
        | go (Var s) = var s
        | go (Not a) = neg (go a)
        | go (And (a, b)) = conj (go a, go b)
        | go (Or (a, b)) = disj (go a, go b)
        | go (Imp (a, b)) = imp (go a, go b)
        | go (Iff (a, b)) = iff (go a, go b)
    in go end

  fun size p =
    fold {var = fn _ => 1, neg = fn n => n + 1,
          conj = fn (a, b) => a + b + 1, disj = fn (a, b) => a + b + 1,
          imp = fn (a, b) => a + b + 1, iff = fn (a, b) => a + b + 1,
          top = 1, bot = 1} p

  fun depth p =
    let fun m (a, b) = Int.max (a, b) + 1
    in fold {var = fn _ => 0, neg = fn n => n + 1, conj = m, disj = m,
             imp = m, iff = m, top = 0, bot = 0} p
    end

  (* constructor order: FalseP < TrueP < Var < Not < And < Or < Imp < Iff,
     then the arguments left to right *)
  fun compare (p, q) =
    let
      fun rank FalseP = 0 | rank TrueP = 1 | rank (Var _) = 2 | rank (Not _) = 3
        | rank (And _) = 4 | rank (Or _) = 5 | rank (Imp _) = 6 | rank (Iff _) = 7
      fun two ((a, b), (c, d)) =
        (case compare (a, c) of EQUAL => compare (b, d) | ord => ord)
    in
      case (p, q) of
        (Var a, Var b) => String.compare (a, b)
      | (Not a, Not b) => compare (a, b)
      | (And x, And y) => two (x, y)
      | (Or x, Or y) => two (x, y)
      | (Imp x, Imp y) => two (x, y)
      | (Iff x, Iff y) => two (x, y)
      | _ => Int.compare (rank p, rank q)
    end

  (* The distinct subformulas in `compare` order.

     `compare` is the lexicographic order of the preorder token strings
     (constructors by rank, variables by name), and the subformulas of `p`
     are the terms that start at each position of its token string.  No
     term's string is a proper prefix of another's, so two different
     subformulas compare as the suffixes that start where they start: the
     order wanted is the suffix order of the token string.  Sorting the
     subformulas with `compare` directly costs a comparison proportional to
     the common prefix, which is quadratic on a long chain; here the suffixes
     are sorted by prefix doubling (Manber and Myers, "Suffix arrays: a new
     method for on-line string searches", SIAM J. Comput. 22 (1993)), which
     is O(n log^2 n) on every input.  Equal subformulas end up next to each
     other; they are recognised by the longest common prefix of neighbouring
     suffixes (Kasai et al., "Linear-time longest-common-prefix computation
     in suffix arrays and its applications", CPM 2001). *)
  fun subformulas p =
    let
      val names = Vector.fromList (vars p)
      val nv = Vector.length names
      val n = size p
      val node = Array.array (n, p)
      val tok = Array.array (n, 0)
      (* preorder: the term at each position and its head token *)
      fun walk ([], _) = ()
        | walk (q :: rest, i) =
            let
              fun put (t, todo) =
                (Array.update (node, i, q); Array.update (tok, i, t);
                 walk (todo, i + 1))
            in
              case q of
                FalseP => put (0, rest)
              | TrueP => put (1, rest)
              | Var s => put (1 + indexIn names s, rest)
              | Not a => put (nv + 2, a :: rest)
              | And (a, b) => put (nv + 3, a :: b :: rest)
              | Or (a, b) => put (nv + 4, a :: b :: rest)
              | Imp (a, b) => put (nv + 5, a :: b :: rest)
              | Iff (a, b) => put (nv + 6, a :: b :: rest)
            end
      val () = walk ([p], 0)
      (* number of tokens of the term at each position, right to left *)
      val len = Array.array (n, 1)
      fun measure (i, stack) =
        if i < 0 then ()
        else
          let val t = Array.sub (tok, i)
          in
            if t <= nv + 1 then measure (i - 1, 1 :: stack)
            else
              case (t = nv + 2, stack) of
                (true, a :: r) =>
                  (Array.update (len, i, a + 1); measure (i - 1, (a + 1) :: r))
              | (false, a :: b :: r) =>
                  (Array.update (len, i, a + b + 1);
                   measure (i - 1, (a + b + 1) :: r))
              | _ => raise Fail "Logic.subformulas: bad token string"
          end
      val () = measure (n - 1, [])
      (* suffix array: after the round with step k, `rank` orders the
         suffixes by their first 2k tokens *)
      val rank = Array.tabulate (n, fn i => Array.sub (tok, i))
      val next = Array.array (n, 0)
      fun round (order, k) =
        let
          fun key i = if i + k < n then Array.sub (rank, i + k) else ~1
          fun cmp (i, j) =
            case Int.compare (Array.sub (rank, i), Array.sub (rank, j)) of
              EQUAL => Int.compare (key i, key j)
            | ord => ord
          val sorted = sortStable cmp order
          fun number ([], _, r) = r
            | number (i :: rest, prev, r) =
                let val r = if prev >= 0 andalso cmp (prev, i) = EQUAL then r
                            else r + 1
                in Array.update (next, i, r); number (rest, i, r) end
          val top = number (sorted, ~1, ~1)
        in
          Array.copy {src = next, dst = rank, di = 0};
          if top = n - 1 then sorted else round (sorted, 2 * k)
        end
      val sa = Vector.fromList (round (List.tabulate (n, fn i => i), 1))
      (* lcp[r]: tokens shared by the suffixes at places r - 1 and r *)
      val lcp = Array.array (n, 0)
      fun common (i, j, h) =
        if i + h < n andalso j + h < n
           andalso Array.sub (tok, i + h) = Array.sub (tok, j + h)
        then common (i, j, h + 1) else h
      fun kasai (i, h) =
        if i >= n then ()
        else
          let val r = Array.sub (rank, i)
          in
            if r = 0 then kasai (i + 1, 0)
            else
              let val h = common (i, Vector.sub (sa, r - 1), h)
              in Array.update (lcp, r, h);
                 kasai (i + 1, if h > 0 then h - 1 else 0)
              end
          end
      val () = kasai (0, 0)
      (* a suffix that shares its whole first term with the one before it
         starts with the same subformula *)
      fun collect (r, acc) =
        if r < 0 then acc
        else
          let val i = Vector.sub (sa, r)
          in
            if r > 0 andalso Array.sub (lcp, r) >= Array.sub (len, i)
            then collect (r - 1, acc)
            else collect (r - 1, Array.sub (node, i) :: acc)
          end
    in collect (n - 1, []) end

  fun subst f =
    fold {var = fn s => (case f s of SOME q => q | NONE => Var s),
          neg = Not, conj = And, disj = Or, imp = Imp, iff = Iff,
          top = TrueP, bot = FalseP}

  fun rename f = subst (fn s => SOME (Var (f s)))

  (* the dual: swap & with |, 1 with 0.  `a -> b` is `!a | b`, whose dual is
     `!a & b`; the dual of `a <-> b` is its negation. *)
  fun dual p =
    fold {var = Var, neg = Not, conj = Or, disj = And,
          imp = fn (a, b) => And (Not a, b), iff = fn x => Not (Iff x),
          top = FalseP, bot = TrueP} p

  (* ---------------------------------------------------------------- *)
  (* simplification                                                    *)

  (* smart constructors: each assumes its arguments are already simplified
     and returns a simplified formula *)
  fun mkNot TrueP = FalseP
    | mkNot FalseP = TrueP
    | mkNot (Not a) = a
    | mkNot a = Not a

  fun complementary (Not a, b) = a = b
    | complementary (a, Not b) = a = b
    | complementary _ = false

  fun mkAnd (FalseP, _) = FalseP
    | mkAnd (_, FalseP) = FalseP
    | mkAnd (TrueP, b) = b
    | mkAnd (a, TrueP) = a
    | mkAnd (a, b) =
        if a = b then a else if complementary (a, b) then FalseP else And (a, b)

  fun mkOr (TrueP, _) = TrueP
    | mkOr (_, TrueP) = TrueP
    | mkOr (FalseP, b) = b
    | mkOr (a, FalseP) = a
    | mkOr (a, b) =
        if a = b then a else if complementary (a, b) then TrueP else Or (a, b)

  fun mkImp (FalseP, _) = TrueP
    | mkImp (_, TrueP) = TrueP
    | mkImp (TrueP, b) = b
    | mkImp (a, FalseP) = mkNot a
    | mkImp (a, b) =
        if a = b then TrueP
        else if complementary (a, b) then b   (* !x -> x is x; x -> !x is !x *)
        else Imp (a, b)

  fun mkIff (TrueP, b) = b
    | mkIff (a, TrueP) = a
    | mkIff (FalseP, b) = mkNot b
    | mkIff (a, FalseP) = mkNot a
    | mkIff (a, b) =
        if a = b then TrueP
        else if complementary (a, b) then FalseP
        else Iff (a, b)

  fun simplify p =
    fold {var = Var, neg = mkNot, conj = mkAnd, disj = mkOr, imp = mkImp,
          iff = mkIff, top = TrueP, bot = FalseP} p

  fun cofactor (x, b) p =
    let val c = if b then TrueP else FalseP
    in simplify (subst (fn s => if s = x then SOME c else NONE) p) end

  (* ---------------------------------------------------------------- *)
  (* shape predicates                                                  *)

  fun isLiteral (Var _) = true
    | isLiteral (Not (Var _)) = true
    | isLiteral _ = false

  fun isAtomic TrueP = true
    | isAtomic FalseP = true
    | isAtomic q = isLiteral q

  fun isNNF (And (a, b)) = isNNF a andalso isNNF b
    | isNNF (Or (a, b)) = isNNF a andalso isNNF b
    | isNNF q = isAtomic q

  fun allOr (Or (a, b)) = allOr a andalso allOr b
    | allOr q = isAtomic q
  fun allAnd (And (a, b)) = allAnd a andalso allAnd b
    | allAnd q = isAtomic q

  fun isCNF (And (a, b)) = isCNF a andalso isCNF b
    | isCNF q = allOr q
  fun isDNF (Or (a, b)) = isDNF a andalso isDNF b
    | isDNF q = allAnd q

  (* ---------------------------------------------------------------- *)
  (* clause sets                                                       *)

  type literal = string * bool

  fun litCompare ((a, x) : literal, (b, y) : literal) =
    case String.compare (a, b) of
      EQUAL => (case (x, y) of
                  (false, true) => LESS
                | (true, false) => GREATER
                | _ => EQUAL)
    | ord => ord

  fun lexCompare cmp =
    let
      fun go ([], []) = EQUAL
        | go ([], _ :: _) = LESS
        | go (_ :: _, []) = GREATER
        | go (x :: xs, y :: ys) =
            (case cmp (x, y) of EQUAL => go (xs, ys) | ord => ord)
    in go end

  (* does a sorted literal list hold a variable in both polarities?  (the
     two are then adjacent in the order) *)
  fun clash ((a, _) :: (rest as (b, _) :: _)) = a = b orelse clash rest
    | clash (_ : literal list) = false

  (* union of two sorted literal lists; NONE when it would hold a variable
     in both polarities *)
  fun mergeLits (c, d) =
    let
      fun go ([], ys, acc) = fin (List.revAppend (acc, ys))
        | go (xs, [], acc) = fin (List.revAppend (acc, xs))
        | go (x :: xs, y :: ys, acc) =
            (case litCompare (x, y) of
               LESS => go (xs, y :: ys, x :: acc)
             | EQUAL => go (xs, ys, x :: acc)
             | GREATER => go (x :: xs, ys, y :: acc))
      and fin l = if clash l then NONE else SOME l
    in go (c, d, []) end

  (* the sorted literal lists of a set, as a trie: a node says whether a list
     ends there and holds its continuations sorted by literal *)
  datatype trie = Trie of bool * (literal * trie) vector

  (* `sets` sorted by `lexCompare litCompare`, without duplicates.  Nothing is
     stored below a node where a list ends: every list that continues from
     there has that one as a subset. *)
  fun trieOf sets =
    let
      fun close (l, tails, out) = (l, trieOf (List.rev tails)) :: out
      fun runs ([], NONE, out) = List.rev out
        | runs ([], SOME (l, tails), out) = List.rev (close (l, tails, out))
        | runs ([] :: more, cur, out) = runs (more, cur, out)
        | runs ((x :: xs) :: more, NONE, out) = runs (more, SOME (x, [xs]), out)
        | runs ((x :: xs) :: more, SOME (l, tails), out) =
            if x = l then runs (more, SOME (l, xs :: tails), out)
            else runs (more, SOME (x, [xs]), close (l, tails, out))
    in
      case sets of
        [] :: _ => Trie (true, Vector.fromList [])
      | _ => Trie (false, Vector.fromList (runs (sets, NONE, [])))
    end

  (* binary search in a slice of a vector sorted by literal *)
  fun findLit (get, x, lo, hi) =
    if lo >= hi then NONE
    else
      let val mid = (lo + hi) div 2
      in case litCompare (x, get mid) of
           EQUAL => SOME mid
         | LESS => findLit (get, x, lo, mid)
         | GREATER => findLit (get, x, mid + 1, hi)
      end

  (* does the trie hold a proper subset of the sorted list `c`?  A subset is
     a path along a subsequence of `c`; one that ends before all of `c` is
     used is proper.  At each node the shorter of the two sorted sequences
     (continuations, rest of `c`) is searched in the other, so a query costs
     at most the size of the trie times a logarithm, and for short lists far
     less: at most 2^(length c) nodes. *)
  fun hasProperSubset root c =
    let
      val q = Vector.fromList c
      val n = Vector.length q
      fun visit (Trie (ends, kids), i, d) =
        (ends andalso d < n) orelse
        let
          val k = Vector.length kids
          fun down (t, j) = visit (#2 (Vector.sub (kids, t)), j + 1, d + 1)
          fun byKid t =
            t < k andalso
            ((case findLit (fn m => Vector.sub (q, m),
                            #1 (Vector.sub (kids, t)), i, n) of
                SOME j => down (t, j)
              | NONE => false)
             orelse byKid (t + 1))
          fun byLit j =
            j < n andalso
            ((case findLit (fn m => #1 (Vector.sub (kids, m)),
                            Vector.sub (q, j), 0, k) of
                SOME t => down (t, j)
              | NONE => false)
             orelse byLit (j + 1))
        in if k <= n - i then byKid 0 else byLit i end
    in visit (root, 0, 0) end

  (* drop duplicates and every list that has another as a subset; the rest
     come shortest first, then literal by literal.  A list is dropped exactly
     when the set holds a proper subset of it, so the trie is built once from
     all of them. *)
  fun reduceSets [] = []
    | reduceSets [c] = [c]
    | reduceSets sets =
        let
          val sorted = sortUnique (lexCompare litCompare) sets
          val root = trieOf sorted
          val kept = List.filter (not o hasProperSubset root) sorted
          val sized = List.map (fn c => (List.length c, c)) kept
        in
          List.map #2
            (sortStable (fn ((m, _), (n, _)) => Int.compare (m, n)) sized)
        end

  (* `cnf` chooses clauses (sets joined by &, literals by |) or terms (the
     other way round).  Works on an NNF.  The connective between sets is a
     union, the one inside a set a pairwise merge; a set with a complementary
     pair is dropped.  A run of one connective is flattened through a work
     list and handled in one step: the sets of a union are gathered and
     reduced once, the literals of a merge are sorted into one set once.  So
     a formula already in clause form costs a sort, not a pass per node.  The
     result does not depend on where the reductions happen: it is the set of
     minimal lists of the full distribution. *)
  fun setsOf cnf p =
    let
      fun product (xs, ys) =
        List.foldr
          (fn (x, acc) =>
             List.foldr (fn (y, acc) =>
                           case mergeLits (x, y) of
                             SOME l => l :: acc
                           | NONE => acc) acc ys)
          [] xs
      (* the operands of a binary node, and whether it is a union *)
      fun args (And x) = SOME (cnf, x)
        | args (Or x) = SOME (not cnf, x)
        | args _ = NONE
      (* operands of the maximal run of unions (or of merges) at the root *)
      fun flat (_, [], acc) = acc
        | flat (union, r :: rest, acc) =
            (case args r of
               SOME (u, (a, b)) =>
                 if u = union then flat (union, a :: b :: rest, acc)
                 else flat (union, rest, r :: acc)
             | NONE => flat (union, rest, r :: acc))
      fun lit (Var s) = SOME (s, true)
        | lit (Not (Var s)) = SOME (s, false)
        | lit _ = NONE
      fun go TrueP = if cnf then [] else [[]]
        | go FalseP = if cnf then [[]] else []
        | go r =
            (case (lit r, args r) of
               (SOME l, _) => [[l]]
             | (NONE, NONE) =>
                 raise Fail "Logic.setsOf: not in negation normal form"
             | (NONE, SOME (true, _)) =>
                 reduceSets
                   (List.foldl
                      (fn (x, acc) =>
                         case lit x of
                           SOME l => [l] :: acc
                         | NONE => List.revAppend (go x, acc))
                      [] (flat (true, [r], [])))
             | (NONE, SOME (false, _)) =>
                 let
                   val operands = flat (false, [r], [])
                   val base = sortUnique litCompare (List.mapPartial lit operands)
                   val others = List.filter (fn x => not (isSome (lit x))) operands
                 in
                   if clash base then []
                   else
                     List.foldl
                       (fn (x, acc) =>
                          case acc of
                            [] => []
                          | _ => reduceSets (product (acc, go x)))
                       [base] others
                 end)
    in go (nnfWith cnf p) end

  val cnfClauses = setsOf true
  val dnfTerms = setsOf false

  fun litProp (s, true) = Var s
    | litProp (s, false) = Not (Var s)

  (* left-nested chain of `opr` over a non-empty list *)
  fun chain _ unit [] = unit
    | chain opr _ (x :: xs) = List.foldl (fn (y, acc) => opr (acc, y)) x xs

  fun fromClauses cls =
    chain And TrueP (List.map (chain Or FalseP o List.map litProp) cls)
  fun fromTerms terms =
    chain Or FalseP (List.map (chain And TrueP o List.map litProp) terms)

  fun numbered cls =
    let
      val names = sortUnique String.compare (List.concat (List.map (List.map #1) cls))
      val v = Vector.fromList names
      fun lit (s, b) = if b then indexIn v s else ~ (indexIn v s)
    in (List.map (List.map lit) cls, names) end

  (* ---------------------------------------------------------------- *)
  (* definitional CNF                                                  *)

  (* One fresh variable d per connective other than `!`, with clauses for
     d -> (x op y) when the subformula occurs positively and (x op y) -> d
     when it occurs negatively.  Tseitin's translation emits both halves
     everywhere; Plaisted and Greenbaum's emits only the half the polarity
     needs (both below a `<->`, whose operands occur in both polarities). *)
  fun tseitinWith pg p =
    let
      val names = vars p
    in
      case simplify p of
        TrueP => ([], names)
      | FalseP => ([[]], names)
      | q =>
          let
            val v = Vector.fromList names
            val next = ref (Vector.length v)
            val out = ref ([] : int list list)
            fun emit c = out := c :: !out
            fun go (r, pos, neg) =
              let
                val pos' = pos orelse not pg
                val neg' = neg orelse not pg
                fun def (x, y, ifPos, ifNeg) =
                  let val d = (next := !next + 1; !next)
                  in
                    if pos' then List.app emit (ifPos (d, x, y)) else ();
                    if neg' then List.app emit (ifNeg (d, x, y)) else ();
                    d
                  end
              in
                case r of
                  Var s => indexIn v s
                | Not a => ~ (go (a, neg, pos))
                | And (a, b) =>
                    def (go (a, pos, neg), go (b, pos, neg),
                         fn (d, x, y) => [[~d, x], [~d, y]],
                         fn (d, x, y) => [[d, ~x, ~y]])
                | Or (a, b) =>
                    def (go (a, pos, neg), go (b, pos, neg),
                         fn (d, x, y) => [[~d, x, y]],
                         fn (d, x, y) => [[d, ~x], [d, ~y]])
                | Imp (a, b) =>
                    def (go (a, neg, pos), go (b, pos, neg),
                         fn (d, x, y) => [[~d, ~x, y]],
                         fn (d, x, y) => [[d, x], [d, ~y]])
                | Iff (a, b) =>
                    def (go (a, true, true), go (b, true, true),
                         fn (d, x, y) => [[~d, ~x, y], [~d, x, ~y]],
                         fn (d, x, y) => [[d, x, y], [d, ~x, ~y]])
                | _ => raise Fail "Logic.tseitin: constant after simplify"
              end
            val root = go (q, true, false)
          in
            emit [root];
            (List.rev (!out), names)
          end
    end

  val tseitin = tseitinWith false
  val tseitinPG = tseitinWith true

  (* ---------------------------------------------------------------- *)
  (* truth tables as data and as text                                  *)

  exception Table of string

  fun minterm row =
    chain And TrueP (List.map litProp row)
  (* the clause that is false exactly on `row` *)
  fun maxterm row =
    chain Or FalseP (List.map (fn (s, b) => litProp (s, not b)) row)

  (* row numbers (from 0, in truth-table order) whose value is `want` *)
  fun rowsWhere want p =
    let
      val (_, found) =
        foldAssignments (vars p)
          (fn (row, (i, acc)) =>
             (i + 1, if eval (envOf row) p = want then i :: acc else acc))
          (0, [])
    in List.rev found end

  val minterms = rowsWhere true
  val maxterms = rowsWhere false

  fun toCanonicalDNF p =
    chain Or FalseP
      (List.rev (foldAssignments (vars p)
                   (fn (row, acc) =>
                      if eval (envOf row) p then minterm row :: acc else acc)
                   []))

  fun toCanonicalCNF p =
    chain And TrueP
      (List.rev (foldAssignments (vars p)
                   (fn (row, acc) =>
                      if eval (envOf row) p then acc else maxterm row :: acc)
                   []))

  fun fromTruthTable names values =
    let
      fun distinct [] = true
        | distinct (x :: xs) =
            not (List.exists (fn y => y = x) xs) andalso distinct xs
      val () = if distinct names then ()
               else raise Table "duplicate variable name"
      (* walk the rows in truth-table order, taking one value for each *)
      val (terms, rest) =
        foldAssignments names
          (fn (row, (acc, vs)) =>
             case vs of
               [] => raise Table "too few values for the variables"
             | true :: vs' => (minterm row :: acc, vs')
             | false :: vs' => (acc, vs'))
          ([], values)
    in
      case rest of
        [] => chain Or FalseP (List.rev terms)
      | _ => raise Table "too many values for the variables"
    end

  (* columns a string takes when each code point takes one: the bytes that
     are not UTF-8 continuation bytes (10xxxxxx) *)
  fun width s =
    CharVector.foldl
      (fn (c, n) => if Char.ord c >= 128 andalso Char.ord c < 192 then n
                    else n + 1) 0 s

  fun truthTableString p =
    let
      val names = List.map prettyName (vars p)
      fun bit b = if b then "1" else "0"
      fun pad (s, w) =
        if String.size s >= w then s
        else s ^ CharVector.tabulate (w - String.size s, fn _ => #" ")
      fun dashes n = CharVector.tabulate (n, fn _ => #"-")
      val formula = pretty p
      val left = String.concatWith " " names
      fun line (cells, last) =
        (case cells of
           [] => last
         | _ => String.concatWith " " cells ^ " | " ^ last) ^ "\n"
      val rule =
        (case names of
           [] => dashes (width formula)
         | _ => dashes (width left + 1) ^ "+"
                ^ dashes (width formula + 1)) ^ "\n"
      fun rowLine (row, v) =
        line (ListPair.map (fn (n, (_, b)) => pad (bit b, width n))
                (names, row), bit v)
      val rows =
        List.rev (foldAssignments (vars p)
                    (fn (row, acc) => rowLine (row, eval (envOf row) p) :: acc)
                    [])
    in String.concat (line (names, formula) :: rule :: rows) end
end
