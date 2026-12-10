/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataDDM.Integration.Lean
meta import all StrataDDM.Ion

/-!
# Field projection resolution

Tests for the `fieldProjection` datatype template scope, the field table it
records in `GlobalContext`, and `resolveFieldProjection`.

The resolution and error tests build expressions as ASTs and call
`resolveFieldProjection` directly, because no syntax reaches the resolver yet;
the change that adds the `e.f` syntax tests the same behavior through program text.
-/

meta section

open StrataDDM
open StrataDDM.Elab

#dialect
dialect TestFieldProj;

type int;
type string;
fn intLit (n : Num) : int => n;
fn old (tp : Type, v : tp) : tp => "old " v;

category Binding;
@[declare(name, tp)]
op mkBinding (name : Ident, tp : TypeP) : Binding => @[prec(40)] name " : " tp;

category Bindings;
@[scope(bindings)]
op mkBindings (bindings : CommaSepBy Binding) : Bindings => "(" bindings ")";

category Constructor;
category ConstructorList;

@[constructor(name, fields)]
op constructor_mk (name : Ident, fields : Option (CommaSepBy Binding)) : Constructor =>
  name "(" fields ")";

@[constructorListAtom(c)]
op constructorListAtom (c : Constructor) : ConstructorList => c;

@[constructorListPush(cl, c)]
op constructorListPush (cl : ConstructorList, c : Constructor) : ConstructorList =>
  cl ", " c;

metadata declareDatatype (name : Ident, typeParams : Ident, constructors : Ident,
  testerTemplate : FunctionTemplate, accessorTemplate : FunctionTemplate);

category DatatypeDecl;

@[declareDatatype(name, typeParams, constructors,
    perConstructor([.datatype, .literal "..is", .constructor], [.datatype], .builtin "int"),
    fieldProjection([.datatype, .literal "..", .field], [.datatype], .fieldType))]
op datatype_decl (name : Ident, typeParams : Option Bindings,
                  @[scopeTVar(typeParams)] constructors : ConstructorList) : DatatypeDecl =>
  "datatype " name typeParams " { " constructors " }";

@[declareDatatype(name, typeParams, constructors,
    perConstructor([.datatype, .literal "..is", .constructor], [.datatype], .builtin "int"),
    perField([.datatype, .literal "..", .field], [.datatype], .fieldType))]
op plain_datatype_decl (name : Ident, typeParams : Option Bindings,
                        @[scopeTVar(typeParams)] constructors : ConstructorList) : DatatypeDecl =>
  "plain_datatype " name typeParams " { " constructors " }";

@[scope(datatypes), preRegisterTypes(datatypes)]
op command_datatypes (datatypes : NewlineSepBy DatatypeDecl) : Command =>
  datatypes ";\n";

@[scope(datatypes)]
op command_datatypes_seq (datatypes : NewlineSepBy DatatypeDecl) : Command =>
  "sequential " datatypes ";\n";

@[declare(name, tp)]
op command_const (name : Ident, tp : Type) : Command => "const " name " : " tp ";\n";

@[declareFn(name, b, r)]
op command_fn (name : Ident, b : Bindings, r : Type) : Command =>
  "function " name b " : " r ";\n";
#end

def fieldProjPgm :=
#strata
program TestFieldProj;
datatype Inner { mkInner(b : int) };
datatype Req { mkReq(a : Inner, keyId : string) };
datatype Box (T : Type) { mkBox(v : T) };
datatype Opt { Nothing(), Just(val : int) };
datatype Enum { A(), B() };
datatype Two (A : Type, B : Type) { mkTwo(fst : A, snd : B) };
plain_datatype Plain { mkPlain(p : int) };
const r : Req;
const bx : Box Req;
const bbx : Box (Box Inner);
const s : string;
const tw : Two int string;
const pl : Plain;
function mk(x : int) : Req;
#end

/-! ## The field table

Datatypes declared with `fieldProjection` get entries, `perField` ones don't,
and each entry names its accessor.
-/

-- Every `fieldProjection` datatype has an entry; `Plain` does not.
/-- info: [("Box", ["v"]), ("Enum", []), ("Inner", ["b"]), ("Opt", ["val"]), ("Req", ["a", "keyId"]), ("Two", ["fst", "snd"])] -/
#guard_msgs in
#eval
  let gctx := fieldProjPgm.globalContext
  let entries := gctx.fieldProjections.toList.map fun (d, fields) =>
    ((gctx.nameOf? d).getD "?",
      (fields.toList.map (·.1)).toArray.qsort (fun (a b : String) => a < b) |>.toList)
  IO.println (repr (entries.toArray.qsort
    (fun (a b : String × List String) => a.1 < b.1)).toList)

-- Each entry names the generated accessor.
#guard Id.run do
  let gctx := fieldProjPgm.globalContext
  let some req := gctx.findIndex? "Req" | return false
  let some p := (gctx.fieldsOf? req).bind (·["keyId"]?) | return false
  return gctx.nameOf? p.accessor == some "Req..keyId"

/-! ## Resolution

Projections resolve to accessor applications with the field's type,
instantiated with the datatype's type arguments.
-/

/-- Formats `f` with the names in `tctx` in scope. -/
private def fmt (gctx : GlobalContext) (tctx : TypingContext) (f : StrataFormat) : String :=
  let c := FormatContext.ofDialects fieldProjPgm.dialects gctx
  let s : FormatState := { openDialects := {"Init", "TestFieldProj"} }
  (withBindings tctx.bindings f c s).format.pretty

/-- The global variable `name` of `fieldProjPgm`. -/
private def global (name : String) : Expr :=
  match fieldProjPgm.globalContext.findIndex? name with
  | some idx => .fvar default idx
  | none => panic! s!"unknown global {name}"

/-- The type `name args`, for a datatype declared in `fieldProjPgm`. -/
private def globalType (name : String) (args : Array TypeExpr := #[]) : TypeExpr :=
  match fieldProjPgm.globalContext.findIndex? name with
  | some idx => .fvar default idx args
  | none => panic! s!"unknown global {name}"

/--
Projects `fields` in turn from `e`, printing the resulting expression and its
type, or the error for the first projection that fails. Errors refer to the
projected expression as `e`.
-/
private def project (e : Expr) (fields : List String)
    (tctx : TypingContext := .empty fieldProjPgm.globalContext) : IO Unit := do
  let dialects := fieldProjPgm.dialects
  let mut cur := (e, TypeExprF.placeholder default)
  for f in fields do
    match resolveFieldProjection dialects tctx cur.1 f default default with
    | .ok r => cur := r
    | .error err =>
      IO.println (fmt tctx.globalContext tctx (err.format tctx "e" f))
      return
  IO.println s!"{fmt tctx.globalContext tctx (mformat cur.1)} : {fmt tctx.globalContext tctx (mformat cur.2)}"

/-- info: Req..keyId(r) : string -/
#guard_msgs in #eval project (global "r") ["keyId"]

/-- info: Inner..b(Req..a(r)) : int -/
#guard_msgs in #eval project (global "r") ["a", "b"]

-- The field type is instantiated with the datatype's type arguments.
/-- info: Req..keyId(Box..v(bx)) : string -/
#guard_msgs in #eval project (global "bx") ["v", "keyId"]

/-- info: Inner..b(Box..v(Box..v(bbx))) : int -/
#guard_msgs in #eval project (global "bbx") ["v", "v", "b"]

-- Each type parameter gets its own argument.
/-- info: Two..fst(tw) : int -/
#guard_msgs in #eval project (global "tw") ["fst"]

/-- info: Two..snd(tw) : string -/
#guard_msgs in #eval project (global "tw") ["snd"]

-- A written accessor application: `Box..v`'s type parameter is matched
-- against the argument's type.
/-- info: Req..keyId(Box..v(bx)) : string -/
#guard_msgs in #eval project (.app default (global "Box..v") (.expr (global "bx"))) ["keyId"]

-- Projection from a function result.
/-- info: Inner..b(Req..a(mk(1))) : int -/
#guard_msgs in
#eval
  let one : Expr := .app default (.fn default q`TestFieldProj.intLit) (.num default 1)
  project (.app default (global "mk") (.expr one)) ["a", "b"]

-- A dialect function whose type argument is a placeholder, as with
-- `typecheck off`: the type parameter is matched against the argument's type.
/-- info: Req..keyId(old r) : string -/
#guard_msgs in
#eval
  let oldR : Expr :=
    .app default (.app default (.fn default q`TestFieldProj.old) (.type (.placeholder default)))
      (.expr (global "r"))
  project oldR ["keyId"]

-- An explicit type argument is used as given.
/-- info: Inner..b(old (Req..a(r))) : int -/
#guard_msgs in
#eval
  let oldA : Expr :=
    .app default (.app default (.fn default q`TestFieldProj.old) (.type (globalType "Inner")))
      (.expr (.app default (global "Req..a") (.expr (global "r"))))
  project oldA ["b"]

-- Partial accessors are allowed.
/-- info: Opt..val(o) : int -/
#guard_msgs in
#eval
  let tctx := TypingContext.empty fieldProjPgm.globalContext
    |>.push { ident := "o", kind := .expr (globalType "Opt") }
  project (.bvar default 0) ["val"] tctx

-- Bound variables, with the innermost binding of a name.
/-- info: Inner..b(r) : int -/
#guard_msgs in
#eval
  let tctx := TypingContext.empty fieldProjPgm.globalContext
    |>.push { ident := "r", kind := .expr (globalType "Req") }
    |>.push { ident := "r", kind := .expr (globalType "Inner") }
  project (.bvar default 0) ["b"] tctx

/-- info: Req..keyId(r) : string -/
#guard_msgs in
#eval
  let tctx := TypingContext.empty fieldProjPgm.globalContext
    |>.push { ident := "r", kind := .expr (globalType "Req") }
    |>.push { ident := "q", kind := .expr (globalType "Inner") }
  project (.bvar default 1) ["keyId"] tctx

/-! ## Resolution errors

Each `FieldProjectionError`, as reported to the user.
-/

/-- info: Req has no field missing -/
#guard_msgs in #eval project (global "r") ["missing"]

/-- info: Enum has no field x -/
#guard_msgs in
#eval
  let tctx := TypingContext.empty fieldProjPgm.globalContext
    |>.push { ident := "en", kind := .expr (globalType "Enum") }
  project (.bvar default 0) ["x"] tctx

/-- info: e has type Enum -> int, which has no fields -/
#guard_msgs in #eval project (global "Enum..isA") ["x"]

/-- info: e has type string, which has no fields -/
#guard_msgs in #eval project (global "r") ["keyId", "x"]

/-- info: this dialect does not declare field projection for Plain -/
#guard_msgs in #eval project (global "pl") ["p"]

/-- info: e has type T, a type variable, so its fields are not known -/
#guard_msgs in
#eval
  let tctx := TypingContext.empty fieldProjPgm.globalContext
    |>.push { ident := "T", kind := .tvar default "T" }
    |>.push { ident := "x", kind := .expr (.tvar default "T") }
  project (.bvar default 0) ["f"] tctx

/-- info: e has type T, a type variable, so its fields are not known -/
#guard_msgs in
#eval
  let tctx := TypingContext.empty fieldProjPgm.globalContext
    |>.push { ident := "T", kind := .type default [] none }
    |>.push { ident := "x", kind := .expr (.bvar default 0) }
  project (.bvar default 0) ["f"] tctx

-- The type parameter of `old` can't be determined from a placeholder argument.
/-- info: cannot determine the type of e; apply the accessor for f directly -/
#guard_msgs in
#eval
  let tctx := TypingContext.empty fieldProjPgm.globalContext
    |>.push { ident := "x", kind := .expr (.placeholder default) }
  let oldX : Expr :=
    .app default (.app default (.fn default q`TestFieldProj.old) (.type (.placeholder default)))
      (.expr (.bvar default 0))
  project oldX ["f"] tctx

-- An out-of-range bound variable has no type. Parsed programs never produce one.
/-- info: cannot determine the type of e; apply the accessor for keyId directly -/
#guard_msgs in
#eval
  let tctx := TypingContext.empty fieldProjPgm.globalContext
    |>.push { ident := "x", kind := .expr (globalType "Req") }
  project (.bvar default 5) ["keyId"] tctx

/-! ## Scope edge cases

Malformed `fieldProjection` templates are rejected, the scope survives an Ion
round trip, and a failed command rolls back its field table entries.
-/

/--
error: Function template error: fieldProjection template must have parameter types [.datatype] and return type .fieldType
-/
#guard_msgs in
#dialect
dialect BadFieldProjSig;
type int;
category Binding;
@[declare(name, tp)]
op mkBinding (name : Ident, tp : TypeP) : Binding => name " : " tp;
category Bindings;
@[scope(bindings)]
op mkBindings (bindings : CommaSepBy Binding) : Bindings => "(" bindings ")";
category Constructor;
@[constructor(name, fields)]
op constructor_mk (name : Ident, fields : Option (CommaSepBy Binding)) : Constructor =>
  name "(" fields ")";
metadata declareDatatype (name : Ident, typeParams : Ident, constructors : Ident,
  accessorTemplate : FunctionTemplate);
@[declareDatatype(name, typeParams, constructors,
    fieldProjection([.datatype, .literal "..", .field], [.datatype], .builtin "int"))]
op datatype_decl (name : Ident, typeParams : Option Bindings,
                  @[scopeTVar(typeParams)] constructors : Constructor) : Command =>
  "datatype " name typeParams " { " constructors " };";
#end

/--
error: Function template error: at most one fieldProjection template is allowed per datatype declaration
-/
#guard_msgs in
#dialect
dialect BadFieldProjTwice;
type int;
category Binding;
@[declare(name, tp)]
op mkBinding (name : Ident, tp : TypeP) : Binding => name " : " tp;
category Bindings;
@[scope(bindings)]
op mkBindings (bindings : CommaSepBy Binding) : Bindings => "(" bindings ")";
category Constructor;
@[constructor(name, fields)]
op constructor_mk (name : Ident, fields : Option (CommaSepBy Binding)) : Constructor =>
  name "(" fields ")";
metadata declareDatatype (name : Ident, typeParams : Ident, constructors : Ident,
  t1 : FunctionTemplate, t2 : FunctionTemplate);
@[declareDatatype(name, typeParams, constructors,
    fieldProjection([.datatype, .literal "..", .field], [.datatype], .fieldType),
    fieldProjection([.datatype, .literal "!", .field], [.datatype], .fieldType))]
op datatype_decl (name : Ident, typeParams : Option Bindings,
                  @[scopeTVar(typeParams)] constructors : Constructor) : Command =>
  "datatype " name typeParams " { " constructors " };";
#end

/--
error: Function template error: Placeholder 'constructor' is not available in fieldProjection scope
-/
#guard_msgs in
#dialect
dialect BadFieldProjPattern;
type int;
category Binding;
@[declare(name, tp)]
op mkBinding (name : Ident, tp : TypeP) : Binding => name " : " tp;
category Bindings;
@[scope(bindings)]
op mkBindings (bindings : CommaSepBy Binding) : Bindings => "(" bindings ")";
category Constructor;
@[constructor(name, fields)]
op constructor_mk (name : Ident, fields : Option (CommaSepBy Binding)) : Constructor =>
  name "(" fields ")";
metadata declareDatatype (name : Ident, typeParams : Ident, constructors : Ident,
  accessorTemplate : FunctionTemplate);
@[declareDatatype(name, typeParams, constructors,
    fieldProjection([.constructor, .literal "..", .field], [.datatype], .fieldType))]
op datatype_decl (name : Ident, typeParams : Option Bindings,
                  @[scopeTVar(typeParams)] constructors : Constructor) : Command =>
  "datatype " name typeParams " { " constructors " };";
#end

-- The new scope survives a dialect Ion round trip.
#guard
  match FromIon.deserialize (α := Dialect) TestFieldProj.toIon with
  | .ok d => d == TestFieldProj
  | .error _ => false

-- A command that fails part-way is rolled back, including its field table
-- entries: `Fresh` is added, then `Clash` is already defined.
def rollbackSource :=
#strata
program TestFieldProj;
sequential datatype Fresh { mkFresh(z : int) }
datatype Clash { mkClash(w : int) };
#end

def rollbackTarget :=
#strata
program TestFieldProj;
const Clash : int;
#end

#guard Id.run do
  let gctx := rollbackTarget.globalContext
  let some cmd := rollbackSource.commands[0]? | return false
  let (gctx', err) := gctx.addCommandOrRollback rollbackSource.dialects cmd
  return err.isSome && gctx'.vars.size == gctx.vars.size && gctx'.fieldProjections.isEmpty
    && rollbackSource.globalContext.fieldProjections.size == 2

end
