(* logic.sig

   A propositional-logic toolkit in pure Standard ML: a concrete-syntax parser
   and pretty-printer, truth tables, the tautology / satisfiability /
   equivalence decision procedures, and normal-form transforms (NNF, CNF, DNF).

   Dependency-free: the parser is a small hand-rolled recursive-descent parser
   living inside this library (no external parser-combinator dependency is
   vendored).  No FFI, threads, clock or randomness: the same inputs always
   produce the same outputs under MLton and Poly/ML.

   Concrete syntax accepted by `parse`, from loosest to tightest binding:

       <->, <=>      biconditional (IFF)     right-associative
       ->,  =>       implication   (IMP)     right-associative
       <-            reverse implication: `a <- b` is `Imp (b, a)`;
                     same level as `->`, right-associative
       |,   ||       disjunction   (OR)      left-associative
       ^             exclusive or: `a ^ b` is `Not (Iff (a, b))`;
                     left-associative
       &,   &&       conjunction   (AND)     left-associative
       !,   ~        negation      (NOT)     prefix, tightest
       ( ... )       grouping
       1 / true      the constant TrueP
       0 / false     the constant FalseP
       identifiers   variables (letter/underscore then alnum/underscore)
       "any text"    a variable with any other name; \" and \ inside the
                     quotes stand for a quote and a backslash

   The UTF-8 encodings of the usual symbols are read as well: U+00AC for
   not, U+2227 and, U+2228 or, U+2295 xor, U+2192 and U+21D2 implies, U+2190
   reverse implies, U+2194 and U+21D4 iff, U+22A4 true, U+22A5 false.

   `pretty` round-trips: `parse (pretty p)` is logically equivalent to `p`
   (constants render as `1`/`0`, names that are not identifiers in quotes).

   Costs.  Everything that decides by truth table (`truthTable`, `models`,
   `countModels`, `minterms`, the canonical forms) visits 2^n assignments for
   n variables; the yes/no procedures and `findModel` / `counterexample` stop
   at the first deciding row.  `toCNF`, `toDNF`, `cnfClauses` and `dnfTerms`
   are exponential in the worst case, but on a formula that is already in
   the form asked for `cnfClauses` and `dnfTerms` cost a sort.  `tseitin`
   gives a clause list of linear size in O(n log n) time for a formula of
   size n, as do `vars` and (with one more log factor) `subformulas`; none
   of these depends on the shape of the formula or the order of its names.

   Names.  The structure exports `size`, `compare`, `fold`, `depth`,
   `models`, `subst` and `rename`, and the constructors `Ok`, `Error`,
   `Ascii`, `Unicode` and `Latex`.  After `open Logic`, `size` is this
   structure's `prop -> int` and no longer the top-level
   `size : string -> int` (write `String.size` for that). *)

signature LOGIC =
sig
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

  val parse  : string -> prop
  val pretty : prop -> string

  (* sorted (by `String.compare`), de-duplicated variable names; one sort of
     the occurrences *)
  val vars   : prop -> string list

  (* evaluate under an environment mapping variable names to booleans *)
  val eval   : (string -> bool) -> prop -> bool

  (* every assignment over `vars p` (in sorted order), paired with the value;
     rows run from all-false to all-true. *)
  val truthTable : prop -> (((string * bool) list) * bool) list

  val isTautology    : prop -> bool
  val isContradiction : prop -> bool
  val isSatisfiable  : prop -> bool

  (* logically equivalent over the union of their variables *)
  val equiv  : prop -> prop -> bool

  (* normal forms (all truth-table-preserving) *)
  val toNNF  : prop -> prop   (* negations only on variables *)
  val toCNF  : prop -> prop   (* conjunction of disjunctions *)
  val toDNF  : prop -> prop   (* disjunction of conjunctions *)

  (* ---- parsing with positions ---------------------------------------- *)

  datatype 'a result = Ok of 'a | Error of {pos : int, msg : string}

  (* `parse` without the exception.  `pos` is the 0-based byte offset of the
     offending token (the length of the input when it ends too early); `msg`
     is the text `parse` puts in `Parse`.  The messages are those of earlier
     versions; in particular a `<` that starts none of `<->`, `<=>`, `<-`
     still reports "expected '<->' or '<=>'". *)
  val parseResult : string -> prop result

  (* can this name be written without quotes?  (a letter or `_`, then
     letters, digits and `_`, and not `true` or `false`) *)
  val validName : string -> bool

  (* ---- printing ------------------------------------------------------ *)

  datatype style = Ascii | Unicode | Latex

  (* `pretty` with a choice of symbols, same parenthesisation.  `Ascii` is
     `pretty`.  `Unicode` writes the symbols listed above in UTF-8 and is
     read back by `parse`.  `Latex` writes \lnot \land \lor \to
     \leftrightarrow \top \bot for math mode, escapes `_` in names and
     puts a name that is not an identifier in \text{...}, which needs the
     amsmath package.  Inside \text the characters \ { } $ & # _ % ~ ^ are
     escaped and < > | are written \textless{} \textgreater{} \textbar{},
     so they print as themselves with any font encoding; a `"` is left as
     it is (with the default OT1 fonts it prints as a closing double quote),
     runs of spaces collapse as usual in TeX, and the empty name is written
     \text{``''} so that it can be seen. *)
  val prettyWith : {style : style} -> prop -> string

  (* the truth table as text: a header of the variable names and the formula,
     a rule, then one line of 0/1 per row in `truthTable` order, each line
     ending in a newline.  For `a -> b`:

         a b | a -> b
         ----+-------
         0 0 | 1
         0 1 | 1
         1 0 | 0
         1 1 | 1

     A column is as wide as its name, counted in code points (bytes that
     are not UTF-8 continuation bytes), so a quoted name with non-ASCII
     letters keeps the table aligned wherever each code point takes one
     column. *)
  val truthTableString : prop -> string

  (* ---- models -------------------------------------------------------- *)

  (* the environment of an assignment list; unlisted names are false, the
     first binding of a name wins *)
  val envOfList : (string * bool) list -> string -> bool

  (* the first row of the truth table that makes the formula true (false for
     `counterexample`), over `vars p` in order; NONE when there is none.
     Both stop at the row they return. *)
  val findModel      : prop -> (string * bool) list option
  val counterexample : prop -> (string * bool) list option

  (* every satisfying row, in `truthTable` order, and how many there are *)
  val models      : prop -> (string * bool) list list
  val countModels : prop -> int

  (* `entails ps q`: every assignment that makes all of `ps` true makes `q`
     true.  `entails [] q` is `isTautology q`. *)
  val entails : prop list -> prop -> bool

  (* ---- structure ----------------------------------------------------- *)

  (* a total order consistent with `=`: FalseP < TrueP < Var < Not < And <
     Or < Imp < Iff, variables by `String.compare`, then arguments left to
     right *)
  val compare : prop * prop -> order

  (* number of constructors; and the height, 0 for a variable or constant *)
  val size  : prop -> int
  val depth : prop -> int

  (* the distinct subformulas, `p` included, in `compare` order.
     O(n log^2 n) for a formula of size n, long chains included (the order
     is found by suffix sorting, not by comparing formulas pairwise). *)
  val subformulas : prop -> prop list

  (* replace each constructor by a function *)
  val fold : {var : string -> 'a, neg : 'a -> 'a, conj : 'a * 'a -> 'a,
              disj : 'a * 'a -> 'a, imp : 'a * 'a -> 'a, iff : 'a * 'a -> 'a,
              top : 'a, bot : 'a} -> prop -> 'a

  (* simultaneous substitution for variables (NONE leaves one alone), and
     the special case of renaming them *)
  val subst  : (string -> prop option) -> prop -> prop
  val rename : (string -> string) -> prop -> prop

  (* the dual: `&` and `|` swapped, `1` and `0` swapped; `a -> b` becomes
     `!a & b` and `a <-> b` becomes `!(a <-> b)`.  `dual p` is equivalent to
     the negation of `p` with every variable negated. *)
  val dual : prop -> prop

  (* `cofactor (x, b) p`: `p` with the variable `x` fixed to `b`, simplified *)
  val cofactor : string * bool -> prop -> prop

  (* one bottom-up pass of constant folding (all five connectives), double
     negation, and `x op x` / `x op !x` on syntactically equal operands.  The
     result is equivalent to the input, contains a constant only if it is
     `TrueP` or `FalseP` itself, and is a fixed point of `simplify`.
     `toCNF (simplify p)` and `toDNF (simplify p)` are constant-free in the
     same sense; `toCNF` and `toDNF` alone leave constants where they are. *)
  val simplify : prop -> prop

  (* shape tests.  A literal is a variable or a negated variable; the other
     three also accept `TrueP` / `FalseP` wherever a literal may stand, which
     is what `toNNF`, `toCNF` and `toDNF` produce. *)
  val isLiteral : prop -> bool
  val isNNF : prop -> bool   (* only & and | above the literals *)
  val isCNF : prop -> bool   (* any nesting of & over any nesting of | *)
  val isDNF : prop -> bool   (* any nesting of | over any nesting of & *)

  (* ---- clause sets --------------------------------------------------- *)

  (* a variable with its sign: ("a", true) is `a`, ("a", false) is `!a` *)
  type literal = string * bool

  (* `cnfClauses p`: clauses whose conjunction is equivalent to `p`.
     `dnfTerms p`: terms whose disjunction is equivalent to `p`.  In both,
     each inner list is sorted by name with no repeated variable, a clause
     holding `x` and `!x` (a term holding both) is dropped, and so is any
     list that has another as a subset; the lists come shortest first, then
     in literal order (negative before positive).  For clauses `[]` is true
     and a set containing `[]` is false; for terms `[]` is false and `[[]]`
     is true.  Worst case exponential, like `toCNF` / `toDNF`; a formula
     that is already a conjunction of clauses (for `dnfTerms`, a disjunction
     of terms), however it is nested, costs a sort of its literals and of
     its clauses plus the subsumption check, which for short clauses is
     near-linear as well. *)
  val cnfClauses : prop -> literal list list
  val dnfTerms   : prop -> literal list list

  (* back to a formula, left-nested; any literal lists are accepted *)
  val fromClauses : literal list list -> prop
  val fromTerms   : literal list list -> prop

  (* DIMACS-style numbering: the names that occur, sorted, are numbered from
     1; a positive literal is its number, a negative one the negated number.
     The second component lists the names in number order. *)
  val numbered : literal list list -> int list list * string list

  (* definitional CNF (Tseitin 1968): clauses that are satisfiable exactly
     when `p` is, linear in number in the size n of `p` and produced in
     O(n log n) time (the log is the lookup of each variable's number;
     nothing is quadratic in the number of names).  `vars p`, returned as the
     second component, are numbered 1..n in order; each connective of
     `simplify p` other than `!` gets a fresh variable above n, with at most
     3 clauses (4 for `<->`), and a final unit clause asserts the formula.
     Restricted to 1..n, the satisfying assignments of the clauses are
     exactly the models of `p`.  When `simplify p` is `TrueP` the result is
     `[]` and when it is `FalseP` it is `[[]]`; a tautology or contradiction
     that `simplify` does not reduce to a constant is translated like any
     other formula (`(a -> b) & (b -> c) -> (a -> c)` gives 16 clauses, 8
     with `tseitinPG`), so `[]` is not a test for validity.

     `tseitinPG` (Plaisted and Greenbaum 1986) emits only the implication
     direction each subformula's polarity needs: fewer clauses, same
     guarantee. *)
  val tseitin   : prop -> int list list * string list
  val tseitinPG : prop -> int list list * string list

  (* ---- truth tables as data ------------------------------------------ *)

  exception Table of string

  (* the formula, in canonical DNF over `names`, whose truth table has the
     given value column; rows are in `truthTable` order (all-false first, the
     last name varying fastest).  Raises `Table` unless there are exactly 2^k
     values for k distinct names. *)
  val fromTruthTable : string list -> bool list -> prop

  (* row numbers, from 0 in `truthTable` order, where the formula is true
     (`minterms`) or false (`maxterms`) *)
  val minterms : prop -> int list
  val maxterms : prop -> int list

  (* sum of minterms / product of maxterms over `vars p`, left-nested;
     `FalseP` and `TrueP` when there are none *)
  val toCanonicalDNF : prop -> prop
  val toCanonicalCNF : prop -> prop
end
