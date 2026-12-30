/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataDDM.Integration.Lean
meta import all StrataDDM.Ion

/-!
# Field projection resolution

Tests for the `fieldProjection` datatype template scope and the field table it
records in `GlobalContext`. `FieldProjectionSyntax.lean` tests
`resolveFieldProjection` through program text, except for the cases here, which
call it directly.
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
fn pick (tp : Type, a : tp, b : tp) : tp => "pick " a " " b;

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
datatype Two (A : Type, B : Type) { mkTwo(fst : A, snd : B) };
datatype Opt { Nothing(), Just(val : int) };
datatype Enum { A(), B() };
plain_datatype Plain { mkPlain(p : int) };
const r : Req;
const bx : Box Req;
const bbx : Box (Box Inner);
const t : Two Req Inner;
const s : string;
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

/-! ## Direct resolver calls

These cases can't be written in program text, so they call the resolver.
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

-- An explicit type argument is used as given.
/-- info: Inner..b(old (Req..a(r))) : int -/
#guard_msgs in
#eval
  let oldA : Expr :=
    .app default (.app default (.fn default q`TestFieldProj.old) (.type (globalType "Inner")))
      (.expr (.app default (global "Req..a") (.expr (global "r"))))
  project oldA ["b"]

-- An out-of-range bound variable has no type. Parsed programs never produce one.
/-- info: cannot determine the type of e; apply the accessor for keyId directly -/
#guard_msgs in
#eval
  let tctx := TypingContext.empty fieldProjPgm.globalContext
    |>.push { ident := "x", kind := .expr (globalType "Req") }
  project (.bvar default 5) ["keyId"] tctx

-- In a dialect without `dotProjection`, the accessors of a datatype with two type
-- parameters take their types from the arguments in the order written.
/--
info: Req..keyId(Two..fst(t)) : string
Inner..b(Two..snd(t)) : int
-/
#guard_msgs in
#eval do
  project (global "t") ["fst", "keyId"]
  project (global "t") ["snd", "b"]

/-! ## Conflicting type arguments

With `typecheck off`, arguments can instantiate a type parameter differently.
The projection is then refused rather than resolved against either type.
-/

/-- The type `T -> T -> T` for a type variable `T`. -/
private def pickType : TypeExpr :=
  let t : TypeExpr := .tvar default "T"
  .arrow default t (.arrow default t t)

/-- `fieldProjPgm`'s context with a global `gpick : T -> T -> T`. -/
private def pickCtx : TypingContext :=
  .empty (fieldProjPgm.globalContext.ensureDefined "gpick" (.expr pickType))

private def gpick (a b : Expr) : Expr :=
  let idx := fieldProjPgm.globalContext.vars.size
  .app default (.app default (.fvar default idx) (.expr a)) (.expr b)

private def pick (tp : TypeExpr) (a b : Expr) : Expr :=
  .app default (.app default (.app default (.fn default q`TestFieldProj.pick) (.type tp))
    (.expr a)) (.expr b)

/-- info: Req..keyId(gpick(r, r)) : string -/
#guard_msgs in #eval project (gpick (global "r") (global "r")) ["keyId"] pickCtx

/-- info: cannot determine the type of e; apply the accessor for keyId directly -/
#guard_msgs in #eval project (gpick (global "r") (global "bx")) ["keyId"] pickCtx

/-- info: cannot determine the type of e; apply the accessor for v directly -/
#guard_msgs in #eval project (gpick (global "bx") (global "r")) ["v"] pickCtx

/-- info: Req..keyId(pick r r) : string -/
#guard_msgs in #eval project (pick (.placeholder default) (global "r") (global "r")) ["keyId"]

/-- info: cannot determine the type of e; apply the accessor for keyId directly -/
#guard_msgs in #eval project (pick (.placeholder default) (global "r") (global "bx")) ["keyId"]

/-- Pushes a type variable `a` and a variable `y : a` onto `tctx`. -/
private def withTVarY (tctx : TypingContext) : TypingContext :=
  tctx |>.push { ident := "a", kind := .tvar default "a" }
    |>.push { ident := "y", kind := .expr (.tvar default "a") }

private def y : Expr := .bvar default 0

-- An argument whose type is a type variable binds nothing, as in type checking.
/-- info: Req..keyId(gpick(y, r)) : string -/
#guard_msgs in #eval project (gpick y (global "r")) ["keyId"] (withTVarY pickCtx)

/-- info: Req..keyId(gpick(r, y)) : string -/
#guard_msgs in #eval project (gpick (global "r") y) ["keyId"] (withTVarY pickCtx)

/-- info: Req..keyId(pick r y) : string -/
#guard_msgs in
#eval project (pick (.placeholder default) (global "r") y) ["keyId"]
  (withTVarY (.empty fieldProjPgm.globalContext))

/-- info: Req..keyId(pick y r) : string -/
#guard_msgs in
#eval project (pick (.placeholder default) y (global "r")) ["keyId"]
  (withTVarY (.empty fieldProjPgm.globalContext))

/-- Pushes a type variable `a` and a variable `z : Box a` onto `tctx`. -/
private def withBoxZ (tctx : TypingContext) : TypingContext :=
  tctx |>.push { ident := "a", kind := .tvar default "a" }
    |>.push { ident := "z", kind := .expr (globalType "Box" #[.tvar default "a"]) }

private def z : Expr := .bvar default 0

-- `Box a` agrees with `Box Req`, so the first instantiation is kept and the
-- result depends on argument order.
/-- info: Req..keyId(Box..v(gpick(bx, z))) : string -/
#guard_msgs in #eval project (gpick (global "bx") z) ["v", "keyId"] (withBoxZ pickCtx)

/-- info: cannot determine the type of e; apply the accessor for keyId directly -/
#guard_msgs in #eval project (gpick z (global "bx")) ["v", "keyId"] (withBoxZ pickCtx)

/-- `fieldProjPgm`'s context with a global `gunbox : Box T -> T -> T`. -/
private def unboxCtx : TypingContext :=
  let t : TypeExpr := .tvar default "T"
  let tp : TypeExpr := .arrow default (globalType "Box" #[t]) (.arrow default t t)
  .empty (fieldProjPgm.globalContext.ensureDefined "gunbox" (.expr tp))

private def gunbox (a b : Expr) : Expr :=
  let idx := fieldProjPgm.globalContext.vars.size
  .app default (.app default (.fvar default idx) (.expr a)) (.expr b)

private def reqA : Expr := .app default (global "Req..a") (.expr (global "r"))

/-- info: Req..keyId(gunbox(bx, r)) : string -/
#guard_msgs in #eval project (gunbox (global "bx") (global "r")) ["keyId"] unboxCtx

/-- info: Req..keyId(gunbox(y, r)) : string -/
#guard_msgs in #eval project (gunbox y (global "r")) ["keyId"] (withTVarY unboxCtx)

-- An argument whose type does not have the shape of its parameter's type.
/-- info: cannot determine the type of e; apply the accessor for b directly -/
#guard_msgs in #eval project (gunbox (global "r") reqA) ["b"] unboxCtx

/-- info: cannot determine the type of e; apply the accessor for keyId directly -/
#guard_msgs in #eval project (gunbox reqA (global "r")) ["keyId"] unboxCtx

-- An explicit type argument that the argument contradicts.
/-- info: cannot determine the type of e; apply the accessor for b directly -/
#guard_msgs in
#eval
  let oldR : Expr :=
    .app default (.app default (.fn default q`TestFieldProj.old) (.type (globalType "Inner")))
      (.expr (global "r"))
  project oldR ["b"]

/-! ## Agreement with `inferType`

With `typecheck on`, the projected field type agrees with the type `inferType`
gives the accessor application, and with `synthType` of that application.
-/

/-- info: Box Inner, Box Inner, Box Inner -/
#guard_msgs in
#eval show IO Unit from do
  let gctx := fieldProjPgm.globalContext
  let tctx := TypingContext.empty gctx
  let .ok (acc, fieldTp) := resolveFieldProjection fieldProjPgm.dialects tctx (global "bbx") "v"
      default default
    | throw <| .userError "projection failed"
  let ctx : ElabContext := {
    dialects := fieldProjPgm.dialects, openDialectSet := {}, typeOrCatDeclMap := {},
    metadataDeclMap := {}, syntaxElabs := {}, globalContext := gctx, missingImport := false,
    inputContext := Lean.Parser.mkInputContext "" "<test>", typecheck := true }
  let (inferred, s) := (inferType tctx acc).run ctx |>.run {}
  if !s.errors.isEmpty then throw <| .userError "inferType failed"
  let some synth := FieldProjection.synthType fieldProjPgm.dialects tctx acc
    | throw <| .userError "synthType failed"
  let f t := fmt gctx tctx (mformat t)
  IO.println s!"{f fieldTp}, {f inferred}, {f synth}"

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
