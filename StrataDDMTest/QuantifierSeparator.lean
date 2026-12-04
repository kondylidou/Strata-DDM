/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataDDM.Integration.Lean
import StrataDDM.Elab

open StrataDDM
meta section
-- Text also reads `Q x . P` as `Q x :: P` for each quantifier character `Q` (`∀`, `∃`, `ε`) in a
-- token of a dialect open for parsing. A quantifier character in no such token, as in a quoted
-- name, a literal or a comment of a dialect without quantifiers, or an `ε` where only `∀` and
-- `∃` are in tokens, leaves the `.` after it alone.

#dialect
dialect NoQuantifier;

category Expression;

op var (name : Ident) : Expression => name;
op str (s : Str) : Expression => s;
op pipe (a : Expression, b : Expression) : Expression => @[prec(10), leftassoc] a " |> " b;

category Clause;

op requires (label : Ident, e : Expression) : Clause => "requires [" label "]: " e ";";
op ensures (label : Ident, e : Expression) : Clause => "ensures [" label "]: " e ";";

op spec (clauses : Seq Clause, entry : Ident) : Command => "spec { " clauses "} cfg " entry ";\n";
op assert (label : Ident, e : Expression) : Command => "assert [" label "]: " e ";\n";
op say (e : Expression) : Command => "say " e ";\n";

#end

#dialect
dialect Quantifier;

category Expression;

op var (name : Ident) : Expression => name;
op pipe (a : Expression, b : Expression) : Expression => @[prec(10), leftassoc] a " |> " b;
op all (x : Ident, b : Expression) : Expression => "∀ " x " :: " b;
op ex (x : Ident, b : Expression) : Expression => "∃ " x " :: " b;
op eps (x : Ident, b : Expression) : Expression => "ε " x " :: " b;
op after (s : Str, e : Expression) : Expression => "after " s " " e;

op say (e : Expression) : Command => "say " e ";\n";

#end

#dialect
dialect QuantifierImport;
import Quantifier;

op shout (e : Quantifier.Expression) : Command => "shout " e ";\n";

#end

-- Quantifier characters only inside longer tokens, and no `ε` token.
#dialect
dialect Compound;

category Expression;

op var (name : Ident) : Expression => name;
op unique (x : Ident, b : Expression) : Expression => "∃! " x " :: " b:0;
op paren (x : Ident, b : Expression) : Expression => "(∀ " x " :: " b:0 ")";

op say (e : Expression) : Command => "say " e ";\n";
op field (e : Ident, f : Ident) : Command => "get " e " . " f ";\n";

#end

#dialect
dialect AddQuantifier;
import NoQuantifier;

op ex (x : Ident, b : NoQuantifier.Expression) : NoQuantifier.Expression => "∃ " x " :: " b;

#end

#dialect
dialect |Dotted.Q|;
import Quantifier;

#end

-- Downstream readers call the program reader positionally, so its signature stays.
example : (loader : Elab.LoadedDialects) → Lean.Environment → Parser.InputContext →
    (dialect : DialectName) → dialect ∈ loader.dialects → String.Pos.Raw → String.Pos.Raw →
    Except (Array Lean.Message) Program :=
  @Elab.elabProgramRest

-- A quantifier in a quoted clause label leaves a dotted name after it unchanged.
/--
info: program NoQuantifier;
spec { requires [|∀|]: x;} cfg |.e|;
spec { ensures [|∀|]: x;} cfg a.e;
spec { requires [|∃|]: x;} cfg a.e;
spec { ensures [|x ∃|]: x;} cfg |.e|;
spec { ensures [|ε|]: x;} cfg a.e;
assert [|∀|]: |.e|;
-/
#guard_msgs in
#eval (#strata
program NoQuantifier;
spec { requires [|∀|]: x; } cfg |.e|;
spec { ensures [|∀|]: x; } cfg |a.e|;
spec { requires [|∃|]: x; } cfg |a.e|;
spec { ensures [|x ∃|]: x; } cfg |.e|;
spec { ensures [|ε|]: x; } cfg |a.e|;
assert [|∀|]: |.e|;
#end).format

-- Labels without a quantifier.
/--
info: program NoQuantifier;
spec { requires [|≥|]: x;} cfg |.e|;
spec { ensures [|é|]: x;} cfg |.e|;
spec { ensures [a]: x;} cfg a.e;
-/
#guard_msgs in
#eval (#strata
program NoQuantifier;
spec { requires [|≥|]: x; } cfg |.e|;
spec { ensures [|é|]: x; } cfg |.e|;
spec { ensures [a]: x; } cfg |a.e|;
#end).format

-- A quantifier in a name quoted with a leading space or with `«»`, in a string literal, in a
-- comment with a quote, or next to a `|>` token leaves the `.` after it alone.
/--
info: program NoQuantifier;
say | ∀.x|;
assert [|∀"|]: |.e|;
say "ε x. x";
assert [a]: |.e|;
say |∀| |> |.e|;
-/
#guard_msgs in
#eval (#strata
program NoQuantifier;
say | ∀.x|;
assert [«∀"»]: |.e|;
say "ε x. x";
// ∀ is "for all
assert [a]: |.e|;
say |∀| |> |.e|;
#end).format

-- The same through the program reader.
/--
info: program NoQuantifier;
spec { ensures [|∀|]: x;} cfg |.e|;
-/
#guard_msgs in
#eval do
  let loaded := Elab.LoadedDialects.ofDialects! #[initDialect, NoQuantifier]
  let input := Parser.stringInputContext "<no-quantifier>" "spec { ensures [|∀|]: x; } cfg |.e|;"
  IO.println (← Elab.parseStrataProgramFromDialect loaded "NoQuantifier" input).format

-- A token in the loader's own `Init` parsers is not one the readers have, since they open the
-- built-in `Init`, so it leaves the `.` after a quantifier alone.
/--
info: program NoQuantifier;
assert [|∀|]: |.e|;
.e
-/
#guard_msgs in
#eval do
  let pctx := Elab.initParsers.add q`Init.QualifiedIdent (Parser.symbolNoAntiquot "∀")
  let loaded := Elab.LoadedDialects.ofDialectsWith! pctx #[initDialect, NoQuantifier]
  let input := Parser.stringInputContext "<loader-init>" "assert [|∀|]: |.e|;"
  IO.print (← Elab.parseStrataProgramFromDialect loaded "NoQuantifier" input).format
  match ← Elab.parseCategoryFromDialect loaded q`Init.Command input with
  | { args := #[_, .op { args := #[.ident _ name], .. }], .. } => IO.println name
  | _ => throw (IO.userError "unexpected parsed command")

/-- A string literal read as written up to the next quote, backslashes included. -/
private def rawStringDecoder : Parser.StringLiteralDecoder := fun input startPos => Id.run do
  let mut pos := startPos.next input
  let mut value := ""
  while pos < input.rawEndPos && pos.get input != '"' do
    value := value.push (pos.get input)
    pos := pos.next input
  if pos < input.rawEndPos then .ok (value, pos.next input) else .error "unterminated string"

private def rawStringLoaded (d : Dialect) : Elab.LoadedDialects :=
  Elab.LoadedDialects.ofDialectsWith!
    { Elab.initParsers with stringLiteralDecoder := some rawStringDecoder } #[initDialect, d]

-- A string read by a consumer's decoder keeps a quantifier and a `.` in it.
/-- info: ∀ x. \ -/
#guard_msgs in
#eval do
  let input := Parser.stringInputContext "<raw-string>" "say \"∀ x. \\\";"
  match ← Elab.parseCategoryFromDialect (rawStringLoaded NoQuantifier) q`Init.Command input with
  | { args := #[.op { args := #[.strlit _ value], .. }], .. } => IO.println value
  | _ => throw (IO.userError "unexpected parsed command")

-- A category reads its text by every loaded dialect: `Init.Command` by a dialect that adds a
-- command, and a category by a dialect that adds a quantifier to it.
/--
info: Quantifier.say
AddQuantifier.ex
-/
#guard_msgs in
#eval do
  let loaded := Elab.LoadedDialects.ofDialects! #[initDialect, Quantifier]
  let input := Parser.stringInputContext "<command>" "say ∀ x . x;"
  IO.println (← Elab.parseCategoryFromDialect loaded q`Init.Command input).name
  let loaded := Elab.LoadedDialects.ofDialects! #[initDialect, NoQuantifier, AddQuantifier]
  let input := Parser.stringInputContext "<extension>" "∃ x . x"
  IO.println (← Elab.parseCategoryFromDialect loaded q`NoQuantifier.Expression input).name

-- A quantifier in code reads `.` as its separator: also after a quote in a comment and next to
-- a `|>` token, in a dialect that imports the quantifier, and in either spelling.
/--
info: program Quantifier;
say ∀ x :: x;
say ∃ x :: x;
say ε x :: x;
say ∀ x :: x;
say ∀ x :: x;
say y |> ∀ x :: x;
-/
#guard_msgs in
#eval (#strata
program Quantifier;
say ∀ x . x;
say ∃ x . x;
say ε x . x;
say ∀ x :: x;
// unit is inches (")
say ∀ x . x;
say y |> ∀ x . x;
#end).format

/--
info: program QuantifierImport;
shout ∀ x :: x;
-/
#guard_msgs in
#eval (#strata
program QuantifierImport;
shout ∀ x . x;
#end).format

-- A consumer's string decoder that keeps a backslash before the closing quote.
/-- info: a\ all -/
#guard_msgs in
#eval do
  let input := Parser.stringInputContext "<raw-string>" "after \"a\\\" ∀ x . x"
  match ← Elab.parseCategoryFromDialect (rawStringLoaded Quantifier) q`Quantifier.Expression input with
  | { args := #[.strlit _ value, .op e], .. } => IO.println s!"{value} {e.name.name}"
  | _ => throw (IO.userError "unexpected parsed expression")

-- A quantifier character inside a longer token reads `.` as its separator.
/--
info: program Compound;
say ∃! x :: x;
say (∀ x :: x);
-/
#guard_msgs in
#eval (#strata
program Compound;
say ∃! x . x;
say (∀ x . x);
#end).format

/--
info: program Compound;
say ∃! x :: x;
program Compound;
say (∀ x :: x);
-/
#guard_msgs in
#eval do
  let loaded := Elab.LoadedDialects.ofDialects! #[initDialect, Compound]
  for text in ["say ∃! x . x;", "say (∀ x . x);"] do
    let input := Parser.stringInputContext "<compound>" text
    IO.print (← Elab.parseStrataProgramFromDialect loaded "Compound" input).format

-- Without an `ε` token, the `.` after an `ε` stays, also after a quantifier. DDM identifiers are
-- ASCII, so a variable `ε` is quoted.
/--
info: program Compound;
say |ε.f|;
get |ε| . x;
say (∀ x :: |ε.f|);
-/
#guard_msgs in
#eval (#strata
program Compound;
say |ε.f|;
get |ε| . x;
say (∀ x . |ε.f|);
#end).format

-- The header is read as written, like the file reader does: a `∀` before it leaves the `.` in
-- the dialect name alone.
/--
info: program Dotted.Q;
say ∀ x :: x;
-/
#guard_msgs in
#eval (#strata
// ∀
program |Dotted.Q|;
say ∀ x . x;
#end).format

-- The header stays as read, so a command's range is in the text as written.
/-- info: say x; -/
#guard_msgs in
#eval do
  let text := "// ∀\nprogram |Dotted.Q|;\nsay x;\n"
  let loaded := Elab.LoadedDialects.ofDialects! #[initDialect, Quantifier, «Dotted.Q»]
  let input := Parser.stringInputContext "<header>" text
  match Elab.elabProgram loaded (← Lean.mkEmptyEnvironment 0) input with
  | .ok { commands := #[{ ann, .. }], .. } =>
    IO.println (String.Pos.Raw.extract text ann.start ann.stop)
  | .ok _ => throw (IO.userError "unexpected commands")
  | .error msgs => throw (IO.userError (← Elab.mkErrorReport msgs))

/-!
Property: reading back what the printer writes, where a token has a quantifier in either
separator spelling, gives the same operations: the program with comments between its lines, and,
without comments, each command as an `Init.Command` and the argument of each `say` as an
expression. Where no token has a quantifier character, it appears in names, literals and
comments; in `Compound` the rewrite works on the raw text, so `∀` and `∃` appear only in its
quantifiers, and `ε` everywhere.

The generator has the shape of Plausible's `Gen`, so Plausible could drive the same generator
and property.
-/
namespace RoundTrip

abbrev Gen := StateM StdGen

def Gen.choose (lo hi : Nat) : Gen Nat := modifyGet (randNat · lo hi)

def Gen.elements {α} [Inhabited α] (xs : Array α) : Gen α :=
  return xs[← Gen.choose 0 (xs.size - 1)]!

def Gen.arrayOf {α} (max : Nat) (g : Gen α) : Gen (Array α) := do
  (Array.range (← Gen.choose 0 max)).mapM fun _ => g

def op (d : Dialect) (name : String) (args : Array Arg) : Operation :=
  { ann := default, name := ⟨d.name, name⟩, args }

def ident (names : Array String) : Gen Arg :=
  return .ident default (← Gen.elements names)

def anyNames : Array String :=
  #["x", "a.e", ".e", "∀", "x ∃", "ε", "ε.f", "∀.x", " ∀.x", "a∃.b", "∀\""]

def anyStrings : Array String := #["", "a.b", "∀ x. y", "ε.", "∃ \"q\" . z", "∀ \\ ."]

def anyComments : Array String := #["// ∀ x", "// ε \"", "// ∃ |", "// a.b ∀"]

def genPlainExpr : Gen Operation := do
  let atom : Gen Operation := do
    if (← Gen.choose 0 1) == 0 then return op NoQuantifier "var" #[← ident anyNames]
    else return op NoQuantifier "str" #[.strlit default (← Gen.elements anyStrings)]
  let first ← atom
  return (← Gen.arrayOf 2 atom).foldl (init := first) fun a b =>
    op NoQuantifier "pipe" #[.op a, .op b]

def genPlainCommand : Gen Operation := do
  match ← Gen.choose 0 2 with
  | 0 => return op NoQuantifier "say" #[.op (← genPlainExpr)]
  | 1 => return op NoQuantifier "assert" #[← ident anyNames, .op (← genPlainExpr)]
  | _ =>
    let clause : Gen Arg := do
      let kind ← Gen.elements #["requires", "ensures"]
      return .op (op NoQuantifier kind #[← ident anyNames, .op (← genPlainExpr)])
    return op NoQuantifier "spec" #[.seq default .none (← Gen.arrayOf 2 clause), ← ident anyNames]

def binders : Array String := #["x", "y", "ε"]

def compoundNames : Array String := #["x", "a.e", ".e", "ε", "ε.f", "x ε"]

def compoundComments : Array String := #["// ε. x", "// a.b", "// \"ε"]

def genCompoundExpr : Nat → Gen Operation
  | 0 => return op Compound "var" #[← ident compoundNames]
  | d + 1 => do
    match ← Gen.choose 0 2 with
    | 0 => genCompoundExpr 0
    | k =>
      return op Compound (if k == 1 then "unique" else "paren")
        #[← ident binders, .op (← genCompoundExpr d)]

/-- The most quantifiers nested in a generated `Compound` expression. -/
def maxDepth : Nat := 3

def genCompoundCommand : Gen Operation := do
  if (← Gen.choose 0 1) == 0 then return op Compound "say" #[.op (← genCompoundExpr maxDepth)]
  else return op Compound "field" #[← ident compoundNames, ← ident compoundNames]

structure Case where
  dialect : Dialect
  commands : Array Operation
  /-- Comment lines, each before the printed line at its index. -/
  comments : Array (Nat × String)
  /-- Whether each ` :: ` the printer writes is spelled ` . ` instead. -/
  dots : Array Bool

def maxCommands : Nat := 4

def genCase : Gen Case := do
  let (dialect, command, comments) :=
    if (← Gen.choose 0 1) == 0 then (NoQuantifier, genPlainCommand, anyComments)
    else (Compound, genCompoundCommand, compoundComments)
  return {
    dialect
    commands := ← Gen.arrayOf maxCommands command
    comments := ← Gen.arrayOf 2 do return (← Gen.choose 0 4, ← Gen.elements comments)
    dots := ← (Array.range (maxCommands * maxDepth)).mapM fun _ => return (← Gen.choose 0 1) == 1
  }

/-- `text` with its `i`th ` :: ` spelled ` . ` where `dots[i]` holds. -/
def respell (dots : Array Bool) (text : String) : String :=
  match text.splitOn " :: " with
  | [] => text
  | first :: rest =>
    rest.zipIdx.foldl (init := first) fun acc (piece, i) =>
      acc ++ (if dots[i]?.getD false then " . " else " :: ") ++ piece

def withComments (comments : Array (Nat × String)) (text : String) : String :=
  "\n".intercalate <| (text.splitOn "\n").zipIdx.flatMap fun (line, i) =>
    (comments.toList.filterMap fun (j, c) => if i == j then some c else none) ++ [line]

/-- What went wrong reading back what the printer writes for `c`, if anything. -/
def roundTrip (c : Case) : IO (Option String) := do
  let loaded := Elab.LoadedDialects.ofDialects! #[initDialect, c.dialect]
  let p := Program.create loaded.dialects c.dialect.name c.commands
  let print (o : Operation) :=
    respell c.dots (mformat o (p.formatContext {}) p.formatState).format.pretty
  let erase (o : Operation) := o.mapAnn fun _ => ()
  let text := withComments c.comments (respell c.dots p.format.pretty)
  let input := Parser.stringInputContext "<program>" text
  match Elab.elabProgram loaded (← Lean.mkEmptyEnvironment 0) input with
  | .error msgs =>
    return some s!"program:\n{text}\n{← msgs.toList.mapM (·.data.toString)}"
  | .ok q =>
    unless q.commands.map erase == c.commands.map erase do
      return some s!"program reads back differently:\n{text}\n{q.format}"
  let readBack (cat : QualifiedIdent) (o : Operation) : IO (Option String) := do
    let text := print o
    try
      let input := Parser.stringInputContext "<category>" text
      let parsed ← Elab.parseCategoryFromDialect loaded cat input
      return if erase parsed == erase o then none
        else some s!"{cat} reads back differently:\n{text}"
    catch e => return some s!"{cat}:\n{text}\n{e}"
  for cmd in c.commands do
    if let some failure ← readBack q`Init.Command cmd then return some failure
    if let #[.op e] := cmd.args then
      if let some failure ← readBack ⟨c.dialect.name, "Expression"⟩ e then return some failure
  return none

/-- Checks `roundTrip` on `count` cases drawn from `seed`, reporting the first failure. -/
def check (count seed : Nat) : IO Unit := do
  let mut g := mkStdGen seed
  for _ in [0:count] do
    let (c, g') := genCase.run g
    g := g'
    if let some failure ← roundTrip c then
      IO.println failure
      return
  IO.println s!"{count} cases read back"

end RoundTrip

/-- info: 300 cases read back -/
#guard_msgs in
#eval RoundTrip.check 300 2026

end
