/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataDDM.Integration.Lean
meta import all StrataDDM.Ion
meta import StrataDDM.BuiltinDialects
meta import StrataDDMTest.Util.ElabText

/-!
# Field projection syntax

Tests for `dialect_option dotProjection on`: lexing a single `.` between names
as its own token, the `e.f` rule in `Init.Expr`, its elaboration to accessor
applications, and pipe-delimiting dotted names when printing.
-/

meta section

open StrataDDM StrataDDM.Test

/-- Prints each error in `text` with its position. -/
def showErrors (text : String) : Lean.CoreM Unit := do
  match ← elabText text with
  | .ok _ => IO.println "no errors"
  | .error msgs =>
    for m in msgs do
      IO.println s!"{m.pos.line}:{m.pos.column}: {← m.data.toString}"

/-- Whether printing `p` and reading it back gives the same commands, source positions aside. -/
def readsBack (p : Program) : Lean.CoreM Bool :=
  elabsTo p.toString p

#dialect
dialect FPBase;

type bool;
type int;
type string;
type Map (K : Type, V : Type);

fn intLit (n : Num) : int => n;
fn eq (tp : Type, a : tp, b : tp) : bool => @[prec(15)] a " == " b;
fn add (a : int, b : int) : int => @[prec(25), leftassoc] a " + " b;
fn neg (a : int) : int => "-" a;
fn old (tp : Type, v : tp) : tp => "old " v;
fn map_get (K : Type, V : Type, m : Map K V, k : K) : V => m "[" k "]";
fn str_len (s : string) : int => "str.len(" s ")";
fn seq_select (s : string) : int => "Sequence.select!(" s ")";

category Binding;
@[declare(name, tp)]
op mkBinding (name : Ident, tp : TypeP) : Binding => name " : " tp:0;

category Bindings;
@[scope(bindings)]
op mkBindings (bindings : CommaSepBy Binding) : Bindings => "(" bindings ")";

fn forall (b : Bindings, @[scope(b)] body : bool) : bool =>
  @[prec(10)] "forall " b " :: " body;

category Constructor;
category ConstructorList;

@[constructor(name, fields)]
op constructor_mk (name : Ident, fields : Option (CommaSepBy Binding)) : Constructor =>
  name "(" fields ")";

@[constructorListAtom(c)]
op constructorListAtom (c : Constructor) : ConstructorList => c;

@[constructorListPush(cl, c)]
op constructorListPush (cl : ConstructorList, c : Constructor) : ConstructorList =>
  cl:0 ", " c:0;

metadata declareDatatype (name : Ident, typeParams : Ident, constructors : Ident,
  accessorTemplate : FunctionTemplate);

category DatatypeDecl;

@[declareDatatype(name, typeParams, constructors,
    fieldProjection([.datatype, .literal "..", .field], [.datatype], .fieldType))]
op datatype_decl (name : Ident, typeParams : Option Bindings,
                  @[scopeTVar(typeParams)] constructors : ConstructorList) : DatatypeDecl =>
  "datatype " name typeParams " { " constructors " }";

@[declareDatatype(name, typeParams, constructors,
    perField([.datatype, .literal "..", .field], [.datatype], .fieldType))]
op plain_datatype_decl (name : Ident, typeParams : Option Bindings,
                        @[scopeTVar(typeParams)] constructors : ConstructorList) : DatatypeDecl =>
  "plain_datatype " name typeParams " { " constructors " }";

@[scope(datatypes), preRegisterTypes(datatypes)]
op command_datatypes (datatypes : NewlineSepBy DatatypeDecl) : Command =>
  datatypes ";\n";

@[declare(name, tp)]
op command_const (name : Ident, tp : Type) : Command => "const " name " : " tp ";\n";

@[declareFn(name, b, r)]
op command_fn (name : Ident, b : Bindings, r : Type) : Command =>
  "function " name b " : " r ";\n";

op command_assert (b : bool) : Command => "assert " b ";\n";

op command_check (b : bool, l : Ident) : Command => "check " b " . " l ";\n";
op command_dt (a : int, l : Ident) : Command => "dt(" a " . " l ")" ";\n";
op command_dot (a : int, l : Ident) : Command => "dot " a "." l ";\n";
op command_stop (a : int) : Command => "stop " a ".\n";
op command_pair (a : Ident, b : Ident) : Command => "pair " a b ";\n";
fn thisv : int => "this";
#end

#dialect
dialect FP;
import FPBase;
dialect_option dotProjection on;
#end

#dialect
dialect FPNoTC;
import FPBase;
dialect_option typecheck off;
dialect_option dotProjection on;
#end

-- `FPBase` does not set the option, so it lexes as before.

-- The option is not inherited: `FPImporter` imports `FP` and lexes as `FPBase` does.
#dialect
dialect FPImporter;
import FP;
#end

#dialect
dialect FPQuant;
import FPBase;
dialect_option dotProjection on;
fn all_lt (b : Binding, bound : int, @[scope(b)] body : bool) : bool =>
  @[prec(10)] "∀ " b " < " bound " :: " body;
fn ex (b : Bindings, @[scope(b)] body : bool) : bool => @[prec(10)] "∃ " b " :: " body;
category PairCmd;
op cat_pair (a : Ident, b : Ident) : PairCmd => "pair " a b ";";
#end

---------------------------------------------------------------------
-- Projection, and its desugaring to accessor applications.
---------------------------------------------------------------------

def projPgm :=
#strata
program FP;
datatype Inner { mkInner(b : int) };
datatype Req { mkReq(a : Inner, keyId : string, n : int, m : Map int int) };
datatype Box (T : Type) { mkBox(v : T) };
datatype Opt { Nothing(), Just(val : int) };
const r : Req;
const bx : Box Req;
const o : Opt;
const s : string;
const k : int;
function mk(x : int) : Req;
assert r.keyId == s;
assert r.a.b == 1;
assert bx.v.keyId == s;
assert mk(1).a.b == 1;
assert (old r).keyId == s;
assert old r.keyId == s;
assert -r.a.b == 1;
assert 1 + r.a.b + r.n == 2;
assert r.m[k] == r.a.b;
assert o.val == 1;
assert «r».keyId == s;
assert forall (r : Req) :: forall (r : Inner) :: r.b == 1;
#end

def pgm1 :=
#strata
program FPNoTC;
datatype Req { mkReq(keyId : string) };
datatype Box (T : Type) { mkBox(v : T) };
const bx : Box (Box Req);
const s : string;
assert bx.v.v.keyId == s;
assert (old bx.v.v).keyId == s;
#end

/--
info: program FP;
datatype Inner { mkInner(b : int) };
datatype Req { mkReq(a : Inner, keyId : string, n : int, m : Map int int) };
datatype Box(T : Type) { mkBox(v : T) };
datatype Opt { Nothing(), Just(val : int) };
const r : Req;
const bx : Box Req;
const o : Opt;
const s : string;
const k : int;
function mk(x : int) : Req;
assert Req..keyId(r) == s;
assert Inner..b(Req..a(r)) == 1;
assert Req..keyId(Box..v(bx)) == s;
assert Inner..b(Req..a(mk(1))) == 1;
assert Req..keyId(old r) == s;
assert old (Req..keyId(r)) == s;
assert -(Inner..b(Req..a(r))) == 1;
assert 1 + Inner..b(Req..a(r)) + Req..n(r) == 2;
assert (Req..m(r))[k] == Inner..b(Req..a(r));
assert Opt..val(o) == 1;
assert Req..keyId(r) == s;
assert forall (r : Req) :: (forall (r : Inner) :: Inner..b(r) == 1);
-/
#guard_msgs in
#eval IO.println projPgm

-- The same program written with accessor calls elaborates to the same commands.
def accessorPgm :=
#strata
program FP;
datatype Inner { mkInner(b : int) };
datatype Req { mkReq(a : Inner, keyId : string, n : int, m : Map int int) };
datatype Box (T : Type) { mkBox(v : T) };
datatype Opt { Nothing(), Just(val : int) };
const r : Req;
const bx : Box Req;
const o : Opt;
const s : string;
const k : int;
function mk(x : int) : Req;
assert Req..keyId(r) == s;
assert Inner..b(Req..a(r)) == 1;
assert Req..keyId(Box..v(bx)) == s;
assert Inner..b(Req..a(mk(1))) == 1;
assert Req..keyId(old r) == s;
assert old Req..keyId(r) == s;
assert -Inner..b(Req..a(r)) == 1;
assert 1 + Inner..b(Req..a(r)) + Req..n(r) == 2;
assert Req..m(r)[k] == Inner..b(Req..a(r));
assert Opt..val(o) == 1;
assert Req..keyId(r) == s;
assert forall (r : Req) :: forall (r : Inner) :: Inner..b(r) == 1;
#end

#guard projPgm.commands.map (·.mapAnn fun _ => ()) == accessorPgm.commands.map (·.mapAnn fun _ => ())

-- A written accessor call, and a binding that is not the innermost.
def projPgm2 :=
#strata
program FP;
datatype Req { mkReq(keyId : string) };
datatype Inner { mkInner(b : int) };
datatype Box (T : Type) { mkBox(v : T) };
const bx : Box Req;
const s : string;
assert Box..v(bx).keyId == s;
assert forall (r : Req) :: forall (q : Inner) :: r.keyId == s;
#end

/--
info: program FP;
datatype Req { mkReq(keyId : string) };
datatype Inner { mkInner(b : int) };
datatype Box(T : Type) { mkBox(v : T) };
const bx : Box Req;
const s : string;
assert Req..keyId(Box..v(bx)) == s;
assert forall (r : Req) :: (forall (q : Inner) :: Req..keyId(r) == s);
-/
#guard_msgs in
#eval IO.println projPgm2

-- Printing then parsing gives the same commands.
/-- info: true -/
#guard_msgs in
#eval readsBack projPgm

---------------------------------------------------------------------
-- Type synthesis with `typecheck off`.
---------------------------------------------------------------------

/--
info: program FPNoTC;
datatype Req { mkReq(keyId : string) };
datatype Box(T : Type) { mkBox(v : T) };
const bx : Box (Box Req);
const s : string;
assert Req..keyId(Box..v(Box..v(bx))) == s;
assert Req..keyId(old (Box..v(Box..v(bx)))) == s;
-/
#guard_msgs in
#eval IO.println pgm1

---------------------------------------------------------------------
-- Lexing.
---------------------------------------------------------------------

-- Double dots, a dot before a digit, escaped names and keyword tokens that
-- contain dots are unchanged; a token wins only if it covers the whole name.
def pgm2 :=
#strata
program FP;
datatype R { mkR(lenX : int, f : int) };
const str : R;
const t : string;
const |a.b| : int;
const x.1 : int;
const x.1y : int;
assert R..f(str) == 1;
assert str.lenX == str.len(t);
assert Sequence.select!(t) == «a.b»;
assert x.1 == x.1y;
#end

/--
info: program FP;
datatype R { mkR(lenX : int, f : int) };
const str : R;
const t : string;
const |a.b| : int;
const x.1 : int;
const x.1y : int;
assert R..f(str) == 1;
assert R..lenX(str) == str.len(t);
assert Sequence.select!(t) == |a.b|;
assert x.1 == x.1y;
-/
#guard_msgs in
#eval IO.println pgm2

-- A field may be spelled like a keyword, and an escaped name can be projected from.
def pgmKeywordField :=
#strata
program FP;
datatype K { mkK(|old| : int) };
const kk : K;
const «q.r» : K;
assert kk.old == «q.r».old;
#end

/--
info: program FP;
datatype K { mkK(old : int) };
const kk : K;
const |q.r| : K;
assert K..old(kk) == K..old(|q.r|);
-/
#guard_msgs in
#eval IO.println pgmKeywordField

-- An escaped field name after `.`.
def pgmEscapedField :=
#strata
program FP;
datatype K { mkK(keyId : int, |old| : int, |x.y| : int) };
const kk : K;
assert kk.|keyId| == kk.«keyId»;
assert kk.|old| == kk.|x.y|;
assert kk.«x.y» == kk.keyId;
#end

/--
info: program FP;
datatype K { mkK(keyId : int, old : int, |x.y| : int) };
const kk : K;
assert K..keyId(kk) == K..keyId(kk);
assert K..old(kk) == |K..x.y|(kk);
assert |K..x.y|(kk) == K..keyId(kk);
-/
#guard_msgs in
#eval IO.println pgmEscapedField

-- Printing then parsing gives the same commands. `old` is left out, as names are printed
-- without quoting keywords.
def pgmEscapedFieldNoKeyword :=
#strata
program FP;
datatype K { mkK(keyId : int, |x.y| : int) };
const kk : K;
assert kk.|keyId| == kk.|x.y|;
assert kk.«x.y» == kk.«keyId»;
#end

/-- info: true -/
#guard_msgs in
#eval readsBack pgmEscapedFieldNoKeyword

-- `a..b.c` lexes as `a..b`, `.`, `c`.
def pgm3 :=
#strata
program FP;
datatype R { mkR(c : int) };
const a..b : R;
assert a..b.c == 1;
#end

/--
info: program FP;
datatype R { mkR(c : int) };
const a..b : R;
assert R..c(a..b) == 1;
-/
#guard_msgs in
#eval IO.println pgm3

-- A name with a single dot must be escaped to be declared.
/--
error: unexpected token '.'; expected ':'
-/
#guard_msgs in
def pgm4 :=
#strata
program FP;
const a.b : int;
#end

-- Without the option, dotted names are single identifiers and print bare.
def pgm5 :=
#strata
program FPBase;
const a.b : int;
const r.f : int;
assert a.b == r.f;
#end

/--
info: program FPBase;
const a.b : int;
const r.f : int;
assert a.b == r.f;
-/
#guard_msgs in
#eval IO.println pgm5

-- Without the option, a rule can still use `.` after an expression.
def pgmCheck :=
#strata
program FPBase;
const a.b : int;
check a.b == 1 . done;
#end

/--
info: program FPBase;
const a.b : int;
check a.b == 1 . done;
-/
#guard_msgs in
#eval IO.println pgmCheck

-- Without the option, `.` after an expression is not a projection.
/--
error: unexpected token '.'; expected ';'
-/
#guard_msgs in
def pgm6 :=
#strata
program FPBase;
datatype R { mkR(f : int) };
function g(x : int) : R;
assert g(1).f == 1;
#end

-- A call needs an identifier head.
/--
error: unexpected token '('; expected ';'
-/
#guard_msgs in
def pgm7 :=
#strata
program FP;
datatype R { mkR(f : int) };
const r : R;
assert r.f(1) == 1;
#end

---------------------------------------------------------------------
-- Errors and their positions.
---------------------------------------------------------------------

def errPrelude := "program FP;
datatype Inner { mkInner(b : int) };
datatype Req { mkReq(a : Inner, keyId : string) };
const r : Req;
const s : string;
"

/-- info: 6:9: Req has no field missing -/
#guard_msgs in
#eval showErrors (errPrelude ++ "assert r.missing == s;")

/-- info: 6:15: r.keyId has type string, which has no fields -/
#guard_msgs in
#eval showErrors (errPrelude ++ "assert r.keyId.x == s;")

/-- info: 6:37: y has type T, a type variable, so its fields are not known -/
#guard_msgs in
#eval showErrors (errPrelude ++ "assert forall (T : Type, y : T) :: y.f == s;")

/-- info: 6:7: Unknown expr identifier undefinedName -/
#guard_msgs in
#eval showErrors (errPrelude ++ "assert undefinedName.f == s;")

-- With typecheck off, the type argument of `old` is matched against its argument's type.
/-- info: 5:43: old y has type T, a type variable, so its fields are not known -/
#guard_msgs in
#eval showErrors ("program FPNoTC;
datatype Req { mkReq(keyId : string) };
const s : string;
" ++ "assert forall (y : Req) :: (old y).keyId == s;
assert forall (T : Type, y : T) :: (old y).f == s;")

-- Two arguments share a type parameter. The first is of a type variable's
-- type, so the parameter is that variable, and the later datatype does not
-- replace it.
#dialect
dialect FPChoice;
import FPBase;
dialect_option dotProjection on;
fn choose (tp : Type, a : tp, b : tp) : tp => "choose(" a ", " b ")";
category TypeVar;
@[declareTVar(name)]
op type_var (name : Ident) : TypeVar => name;
category TypeArgs;
@[scope(args)]
op type_args (args : CommaSepBy TypeVar) : TypeArgs => "<" args ">";
op command_generic (typeArgs : TypeArgs, @[scope(typeArgs)] b : Bindings,
                    @[scope(b)] e : bool) : Command =>
  "generic " typeArgs b " :: " e ";\n";
#end

def choosePrelude := "program FPChoice;
datatype Inner { mkInner(b : int) };
"

/-- info: 3:46: choose(y, i) has type T, a type variable, so its fields are not known -/
#guard_msgs in
#eval showErrors (choosePrelude ++ "generic <T>(y : T, i : Inner) :: choose(y, i).b == 1;")

/-- info: no errors -/
#guard_msgs in
#eval showErrors (choosePrelude ++ "generic <T>(y : T, i : Inner) :: choose(i, y).b == 1;")

/-- info: 3:11: Enum has no field x -/
#guard_msgs in
#eval showErrors "program FP;
datatype Enum { A(), B() };
assert A().x == 1;"

/-- info: 3:9: g has type int -> int, which has no fields -/
#guard_msgs in
#eval showErrors "program FP;
function g(x : int) : int;
assert g.x == 1;"

-- A `perField` datatype in a dialect that opts in.
/-- info: 4:10: this dialect does not declare field projection for Plain -/
#guard_msgs in
#eval showErrors "program FP;
plain_datatype Plain { mkPlain(p : int) };
const pl : Plain;
assert pl.p == 1;"

-- With typecheck off, `None()` has type `Opt _`, so `None().x` has a placeholder
-- type and the type argument of `old` can't be matched against it.
/-- info: 4:22: cannot determine the type of old None().x; apply the accessor for f directly -/
#guard_msgs in
#eval showErrors "program FPNoTC;
datatype Opt (T : Type) { None(), Some(x : T) };
const s : string;
assert (old None().x).f == s;"

---------------------------------------------------------------------
-- Keywords and rules with `.` after an expression.
---------------------------------------------------------------------

-- A keyword before the dot is still its token, so `this.f` is `(this).f`.
/-- info: 2:12: this has type int, which has no fields -/
#guard_msgs in
#eval showErrors "program FP;
assert this.f == 1;"

/-- info: 2:14: this has type int, which has no fields -/
#guard_msgs in
#eval showErrors "program FP;
assert (this).f == 1;"

-- A keyword spelled as Core spells it, `"str.len" "("`, covers `str.len`, so projecting `len`
-- from `str` is written `(str).len` or `|str|.len`.
#dialect
dialect FPCoreLen;
import FPBase;
dialect_option dotProjection on;
fn core_str_len (s : string) : int => "str.len" "(" s ")";
#end

/-- info: 4:14: unexpected token '=='; expected '(' -/
#guard_msgs in
#eval showErrors "program FPCoreLen;
datatype R { mkR(len : int) };
const str : R;
assert str.len == 1;"

def pgmCoreLen :=
#strata
program FPCoreLen;
datatype R { mkR(len : int) };
const str : R;
assert (str).len == 1;
assert |str|.len == 1;
#end

/--
info: program FPCoreLen;
datatype R { mkR(len : int) };
const str : R;
assert R..len(str) == 1;
assert R..len(str) == 1;
-/
#guard_msgs in
#eval IO.println pgmCoreLen

/-- info: true -/
#guard_msgs in
#eval readsBack pgmCoreLen

-- The projection rule needs a field name directly after the `.`, and otherwise backs off, so
-- rules with ` . ` after an expression still parse.
def pgmDotRules :=
#strata
program FP;
datatype R { mkR(f : int) };
const r : R;
check 1 == 1 . done;
check r.f == 1 . done;
dt(1 . b);
dt(r.f . b);
#end

/--
info: program FP;
datatype R { mkR(f : int) };
const r : R;
check 1 == 1 . done;
check R..f(r) == 1 . done;
dt(1 . b);
dt(R..f(r) . b);
-/
#guard_msgs in
#eval IO.println pgmDotRules

/-- info: true -/
#guard_msgs in
#eval readsBack pgmDotRules

/-- info: 4:10: unexpected token '.'; expected ';' -/
#guard_msgs in
#eval showErrors "program FP;
datatype R { mkR(f : int) };
const r : R;
assert (r). f == 1;"

-- A rule with `"."` directly after an expression reads `r.b` as a projection.
/-- info: 4:7: unexpected token ';'; expected '.' -/
#guard_msgs in
#eval showErrors "program FP;
datatype R { mkR(b : int) };
const r : R;
dot r.b;"

-- Type arguments of a datatype with two parameters bind in the order written.
/-- info: no errors -/
#guard_msgs in
#eval showErrors "program FP;
datatype Inner { mkInner(b : int, n : bool) };
datatype Req { mkReq(n : int, keyId : bool) };
datatype Two (A : Type, B : Type) { mkTwo(a : A, c : B) };
const t : Two Req Inner;
assert t.a.keyId;
assert t.c.b == 1;
assert t.a.n == 1;
assert t.c.n;"

-- A `.` that ends the input is not a projection.
/-- info: no errors -/
#guard_msgs in
#eval showErrors "program FP;
stop (1)."

-- With a space before the `.`, it is not a projection either.
def pgmDotSpace :=
#strata
program FP;
datatype R { mkR(f : int) };
const r : R;
check 1 == 1 .done;
check r.f == 1 .f;
#end

/--
info: program FP;
datatype R { mkR(f : int) };
const r : R;
check 1 == 1 . done;
check R..f(r) == 1 . f;
-/
#guard_msgs in
#eval IO.println pgmDotSpace

/-- info: 4:8: unexpected token '.'; expected ';' -/
#guard_msgs in
#eval showErrors "program FP;
datatype R { mkR(f : int) };
const r : R;
assert r .f == 1;"

-- A projection `.` is not the start of a token, such as Init's `.field`, that ends inside a
-- name. A field named exactly like such a token is written quoted.
def pgmDotTokens :=
#strata
program FP;
datatype Req { mkReq(fields : int, field : int, fieldType : int, literal : int, fieldId : int,
  literalValue : int) };
const r : Req;
assert r.fields == 1;
assert r.|field| == 1;
assert r.|fieldType| == 1;
assert r.|literal| == 1;
assert r.fieldId == 1;
assert r.literalValue == 1;
#end

/--
info: program FP;
datatype Req { mkReq(fields : int, field : int, fieldType : int, literal : int, fieldId : int, literalValue : int) };
const r : Req;
assert Req..fields(r) == 1;
assert Req..field(r) == 1;
assert Req..fieldType(r) == 1;
assert Req..literal(r) == 1;
assert Req..fieldId(r) == 1;
assert Req..literalValue(r) == 1;
-/
#guard_msgs in
#eval IO.println pgmDotTokens

/-- info: true -/
#guard_msgs in
#eval readsBack pgmDotTokens

-- Unquoted, such a field name is the token.
/-- info: 4:8: unexpected token '.fieldType'; expected ';' -/
#guard_msgs in
#eval showErrors "program FP;
datatype Req { mkReq(fieldType : int) };
const r : Req;
assert r.fieldType == 1;"

-- A token matched whole is read as without the option, wherever it is.
#dialect
dialect FPPattern;
import FPBase;
dialect_option dotProjection on;
op command_pattern (p : NamePattern) : Command => "pattern " p ";\n";
op command_typeRef (t : TypeRef) : Command => "typeRef " t ";\n";
op command_typeRefEq (t : TypeRef) : Command => "typeRef=" t ";\n";
op command_close (t : TypeRef) : Command => "close)" t ";\n";
op command_bang (t : TypeRef) : Command => "bang!" t ";\n";
op command_typeRefId (t : TypeRef, n : Ident) : Command => "typeRefId " t " " n ";\n";
#end

/-- info: no errors -/
#guard_msgs in
#eval showErrors "program FPPattern;
pattern [ .datatype, .literal \"..\", .field ];
typeRef .fieldType;
typeRef .builtin \"bool\";"

/-- info: no errors -/
#guard_msgs in
#eval showErrors "program FPPattern;
pattern [.datatype,.field];"

-- Out of projection position, a token that ends inside a name is still the token, as
-- without the option.
/-- info: no errors -/
#guard_msgs in
#eval showErrors "program FPPattern;
typeRefId .fieldTypex;"

def pgmTypeRefEq :=
#strata
program FPPattern;
typeRef=.fieldType;
close).fieldType;
bang! .fieldType;
bang!.fieldType;
#end

/--
info: program FPPattern;
typeRef=.fieldType;
close).fieldType;
bang!.fieldType;
bang!.fieldType;
-/
#guard_msgs in
#eval IO.println pgmTypeRefEq

/-- info: true -/
#guard_msgs in
#eval readsBack pgmTypeRefEq

-- With the option, the printer separates a dot-prefixed token from a name printed after it,
-- which would otherwise read back as a projection.
#dialect
dialect FPClose;
import FPBase;
op command_closeName (t : TypeRef, n : Ident) : Command => "close)" t n ";\n";
#end

#dialect
dialect FPCloseOn;
import FPClose;
dialect_option dotProjection on;
#end

def pgmCloseOn :=
#strata
program FPCloseOn;
close).fieldType x;
#end

/--
info: program FPCloseOn;
close).fieldType x;
-/
#guard_msgs in
#eval IO.println pgmCloseOn

/-- info: true -/
#guard_msgs in
#eval readsBack pgmCloseOn

-- Without the option, the output is unchanged.
def pgmCloseOff :=
#strata
program FPClose;
close).fieldType x;
#end

/--
info: program FPClose;
close).fieldTypex;
-/
#guard_msgs in
#eval IO.println pgmCloseOff

/-- info: true -/
#guard_msgs in
#eval readsBack pgmCloseOff

-- A dialect's own dot-prefixed token, and a field with its name, written quoted.
#dialect
dialect FPLen;
import FPBase;
dialect_option dotProjection on;
fn slen (s : string) : int => s ".len";
#end

def pgmLen :=
#strata
program FPLen;
datatype R { mkR(len : int) };
const s : string;
const r : R;
assert (s).len == 1;
assert s.len == 1;
assert r.|len| == 1;
#end

/--
info: program FPLen;
datatype R { mkR(len : int) };
const s : string;
const r : R;
assert s.len == 1;
assert s.len == 1;
assert R..len(r) == 1;
-/
#guard_msgs in
#eval IO.println pgmLen

/-- info: true -/
#guard_msgs in
#eval readsBack pgmLen

-- Projections after a closing bracket, an escaped name, a name ending in a digit and a
-- pipe-delimited name.
/-- info: no errors -/
#guard_msgs in
#eval showErrors "program FP;
datatype Req { mkReq(fields : int, fieldId : int) };
const r2 : Req;
const |a.b| : Req;
const m : Map int Req;
function mk(x : int) : Req;
assert mk(1).fields == 1;
assert (r2).fieldId == 1;
assert m[1].fields == 1;
assert «r2».fieldId == 1;
assert r2.fields == 1;
assert |a.b|.fieldId == 1;"

---------------------------------------------------------------------
-- Dotted names that are also projections.
---------------------------------------------------------------------

-- A projection `x.f` whose text is also a name in scope is an error.
/--
info: 5:7: p.fst is ambiguous, as it is also a name in scope; write |p.fst| for the name or (p).fst for the projection
-/
#guard_msgs in
#eval showErrors "program FP;
datatype P { mkP(fst : int) };
const p : P;
const |p.fst| : int;
assert p.fst == 1;"

/--
info: 3:40: r.fst is ambiguous, as it is also a name in scope; write |r.fst| for the name or (r).fst for the projection
-/
#guard_msgs in
#eval showErrors "program FP;
datatype P { mkP(fst : int) };
assert forall (|r.fst| : int, r : P) :: r.fst == 1;"

def pgmDisambiguated :=
#strata
program FP;
datatype P { mkP(fst : int) };
const p : P;
const |p.fst| : int;
assert |p.fst| == (p).fst;
#end

/--
info: program FP;
datatype P { mkP(fst : int) };
const p : P;
const |p.fst| : int;
assert |p.fst| == P..fst(p);
-/
#guard_msgs in
#eval IO.println pgmDisambiguated

-- Every level of a chain is checked.
/--
info: 6:7: p.a.b is ambiguous, as it is also a name in scope; write |p.a.b| for the name or (p.a).b for the projection
-/
#guard_msgs in
#eval showErrors "program FP;
datatype Inner { mkI(b : int) };
datatype P { mkP(a : Inner) };
const p : P;
const |p.a.b| : int;
assert p.a.b == 1;"

-- An escaped head or field is not ambiguous.
def pgmEscapedNotAmbiguous :=
#strata
program FP;
datatype P { mkP(fst : int) };
const p : P;
const |p.fst| : int;
assert «p».fst == |p|.fst;
assert p.|fst| == p.«fst»;
#end

/--
info: program FP;
datatype P { mkP(fst : int) };
const p : P;
const |p.fst| : int;
assert P..fst(p) == P..fst(p);
assert P..fst(p) == P..fst(p);
-/
#guard_msgs in
#eval IO.println pgmEscapedNotAmbiguous

---------------------------------------------------------------------
-- Importers of a dialect that sets the option.
---------------------------------------------------------------------

-- In `FPImporter`, `r.f` is one name, not a projection.
/-- info: 4:7: Unknown expr identifier r.f -/
#guard_msgs in
#eval showErrors "program FPImporter;
datatype R { mkR(f : int) };
const r : R;
assert r.f == 1;"

-- A dotted name declared in `FPImporter`, where `p` has a field `fst`, so reading `p.fst` as a
-- projection would also elaborate. The printer quotes it, as `FP` may read the text, and the
-- printed program reads back as the same commands.
def pgmImporter :=
#strata
program FPImporter;
datatype P { mkP(fst : int) };
const p : P;
const p.fst : int;
assert p.fst == P..fst(p);
#end

/--
info: program FPImporter;
datatype P { mkP(fst : int) };
const p : P;
const |p.fst| : int;
assert |p.fst| == P..fst(p);
-/
#guard_msgs in
#eval IO.println pgmImporter

/-- info: true -/
#guard_msgs in
#eval readsBack pgmImporter

---------------------------------------------------------------------
-- Quantifier separators.
---------------------------------------------------------------------

-- In a quantifier's binder, `.` between names is a projection, and ` . ` the separator.
def pgmQuant :=
#strata
program FPQuant;
datatype R { mkR(n : int) };
const r : R;
assert ∀ i : int < r.n . i == r.n;
assert ∀ i : int < r.n :: i == 1;
#end

/--
info: program FPQuant;
datatype R { mkR(n : int) };
const r : R;
assert ∀ i : int < R..n(r) :: i == R..n(r);
assert ∀ i : int < R..n(r) :: i == 1;
-/
#guard_msgs in
#eval IO.println pgmQuant

/-- info: true -/
#guard_msgs in
#eval readsBack pgmQuant

-- Any term directly before `.` and a field name is projected from.
def pgmQuantHeads :=
#strata
program FPQuant;
datatype R { mkR(n : int, |q| : int) };
function mk(x : int) : R;
const r : R;
const r' : R;
const m : Map R R;
assert ∀ i : int < mk(1).n . i == 1;
assert ∀ i : int < (r).n . i == 1;
assert ∀ i : int < m[r].n . i == 1;
assert ∀ i : int < «r».n . i == 1;
assert ∀ i : int < r'.n . i == 1;
assert ∀ i : int < r.|q| . i == 1;
assert ∀ i : int < |r|.n . i == 1;
#end

/--
info: program FPQuant;
datatype R { mkR(n : int, q : int) };
function mk(x : int) : R;
const r : R;
const |r'| : R;
const m : Map R R;
assert ∀ i : int < R..n(mk(1)) :: i == 1;
assert ∀ i : int < R..n(r) :: i == 1;
assert ∀ i : int < R..n(m[r]) :: i == 1;
assert ∀ i : int < R..n(r) :: i == 1;
assert ∀ i : int < R..n(|r'|) :: i == 1;
assert ∀ i : int < R..q(r) :: i == 1;
assert ∀ i : int < R..n(r) :: i == 1;
-/
#guard_msgs in
#eval IO.println pgmQuantHeads

/-- info: true -/
#guard_msgs in
#eval readsBack pgmQuantHeads

-- So a `.` separator directly after a closing token is a projection, and needs a space before it.
/-- info: 2:18: unexpected token '.'; expected '::' -/
#guard_msgs in
#eval showErrors "program FPQuant;
assert ∃ (i : int).i == 1;"

def pgmQuantSpaced :=
#strata
program FPQuant;
assert ∃ (i : int) . i == 1;
#end

/--
info: program FPQuant;
assert ∃ (i : int) :: i == 1;
-/
#guard_msgs in
#eval IO.println pgmQuantSpaced

/-- info: true -/
#guard_msgs in
#eval readsBack pgmQuantSpaced

---------------------------------------------------------------------
-- Names ending in `.`.
---------------------------------------------------------------------

-- The lexer splits a final single `.` before `|` or `«`, so such names are pipe-delimited.
def pgmTrailingDot :=
#strata
program FP;
pair |foo.| |x y|;
pair |foo..| |x y|;
#end

/--
info: program FP;
pair |foo.||x y|;
pair foo..|x y|;
-/
#guard_msgs in
#eval IO.println pgmTrailingDot

/-- info: true -/
#guard_msgs in
#eval readsBack pgmTrailingDot

-- Without the option, they print bare.
def pgmTrailingDotBase :=
#strata
program FPBase;
pair |foo.| |x y|;
#end

/--
info: program FPBase;
pair foo.|x y|;
-/
#guard_msgs in
#eval IO.println pgmTrailingDotBase

/-- info: true -/
#guard_msgs in
#eval readsBack pgmTrailingDotBase

---------------------------------------------------------------------
-- `parseCategoryFromDialect`.
---------------------------------------------------------------------

/-- Parses `text` in `cat` with `loaded` and prints the names it pairs. -/
def parsePair (loaded : Elab.LoadedDialects) (text : String)
    (cat : QualifiedIdent := q`Init.Command)
    (lexOptions? : Option Parser.LexOptions := none) : IO Unit := do
  let input := Parser.stringInputContext "<input>" text
  let r ← match lexOptions? with
    | some o => (Elab.parseCategoryFromDialect loaded cat input (lexOptions := o)).toBaseIO
    | none => (Elab.parseCategoryFromDialect loaded cat input).toBaseIO
  match r with
  | .ok { args := #[.ident _ a, .ident _ b], .. } => IO.println s!"{a} {b}"
  | .ok _ => IO.println "unexpected command"
  | .error _ => IO.println "parse error"

-- `.` is lexed for field projection when the dialect that declares the category sets the option,
-- whichever other dialects are loaded, unless the lexer options are given.
/--
info: a.b c
a.b c
parse error
a.b c
parse error
-/
#guard_msgs in
#eval do
  let withFP := Elab.LoadedDialects.ofDialects! #[initDialect, FPBase, FP, FPQuant]
  let withoutFP := Elab.LoadedDialects.ofDialects! #[initDialect, FPBase]
  parsePair withFP "pair a.b c;"
  parsePair withoutFP "pair a.b c;"
  parsePair withFP "pair a.b c;" (cat := q`FPQuant.PairCmd)
  parsePair withFP "pair |a.b| c;" (cat := q`FPQuant.PairCmd)
  parsePair withFP "pair a.b c;" (lexOptions? := some { dotProjection := true })

---------------------------------------------------------------------
-- Dialect options.
---------------------------------------------------------------------

/--
error: Expected 'on' or 'off' for option 'dotProjection'.
-/
#guard_msgs in
#dialect
dialect BadDotProjection;
dialect_option dotProjection maybe;
#end

#guard FP.dotProjection && !FPBase.dotProjection && FPNoTC.dotProjection && !FPNoTC.typecheck

-- The option survives the round trip through `PersistentDialect`, as when a dialect is
-- imported from another module.
#guard (PersistentDialect.ofDialect `FP FP).dialect.dotProjection
#guard !(PersistentDialect.ofDialect `FPBase FPBase).dialect.dotProjection

-- The option survives a dialect Ion round trip.
#guard
  match FromIon.deserialize (α := Dialect) FP.toIon with
  | .ok d => d.dotProjection && d == FP
  | .error _ => false

#guard
  match FromIon.deserialize (α := Dialect) FPBase.toIon with
  | .ok d => !d.dotProjection
  | .error _ => false

-- A printed dialect keeps its options, and reads back as the same dialect. Its declarations
-- have no source positions, so the read dialect is equal to it.
#dialect
dialect FPOpt;
dialect_option typecheck off;
dialect_option dotProjection on;
type t;
category C;
#end

def fpOptPgm := #strata program FPOpt; #end

/--
info: dialect FPOpt;
dialect_option typecheck off;
dialect_option dotProjection on;
type t;
category C;
-/
#guard_msgs in
#eval IO.println fpOptPgm.program.ppDialect!

#guard FPOpt != { FPOpt with dotProjection := false }
#guard FPOpt != { FPOpt with typecheck := true }

/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let input := Parser.stringInputContext "<input>" fpOptPgm.program.ppDialect!.pretty
  let fm ← (DialectFileMap.new .builtin).toIO
  let (d, s) ← (Elab.elabDialect fm input).toIO
  return s.errors.isEmpty && d == FPOpt

-- The same for a dialect with an import.
def fpNoTCPgm := #strata program FPNoTC; #end

/--
info: dialect FPNoTC;
import FPBase;
dialect_option typecheck off;
dialect_option dotProjection on;
-/
#guard_msgs in
#eval IO.println fpNoTCPgm.program.ppDialect!

/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let input := Parser.stringInputContext "<input>" fpNoTCPgm.program.ppDialect!.pretty
  let fm ← DialectFileMap.new (.ofDialects! #[initDialect, headerDialect, StrataDDL, FPBase])
  let (d, s) ← (Elab.elabDialect fm input).toIO
  return s.errors.isEmpty && d == FPNoTC


-- A dialect can declare its own `FieldName` category.
#dialect
dialect FPOwnFieldName;
category FieldName;
op fnm (n : Ident) : FieldName => n;
op useit (f : FieldName) : Command => "use " f ";\n";
#end

/--
info: program FPOwnFieldName;
use abc;
-/
#guard_msgs in
#eval IO.println (#strata program FPOwnFieldName; use abc; #end)

end
