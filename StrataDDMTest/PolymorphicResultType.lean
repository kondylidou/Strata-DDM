/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataDDM.Integration.Lean

/-!
# The result type of a polymorphic function

The type of an application of a polymorphic function (a declared function, or
the constructor or field of a parametric datatype) is its result type with the
type variables replaced by what the argument types give.  An operator that
takes a type parameter from such an argument then finds it.
-/

meta section

#dialect
dialect TestPolyResult;

type bool;
type int;
type Sequence (a : Type);

fn intLit (n : Num) : int => n;
fn trueExpr : bool => "true";
fn eq (tp : Type, a : tp, b : tp) : bool => @[prec(20)] a " == " b;
fn head (A : Type, s : Sequence A) : A => "head" "(" s ")";

category TypeVar;
@[declareTVar(name)]
op type_var (name : Ident) : TypeVar => name;

category TypeArgs;
@[scope(args)]
op type_args (args : CommaSepBy TypeVar) : TypeArgs => "<" args ">";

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
    perConstructor([.datatype, .literal "..is", .constructor], [.datatype], .builtin "bool"),
    perField([.datatype, .literal "..", .field], [.datatype], .fieldType))]
op datatype_decl (name : Ident, typeParams : Option Bindings,
                  @[scopeTVar(typeParams)] constructors : ConstructorList) : DatatypeDecl =>
  "datatype " name typeParams " { " constructors " }";

@[scope(datatypes), preRegisterTypes(datatypes)]
op command_datatypes (datatypes : NewlineSepBy DatatypeDecl) : Command =>
  datatypes ";\n";

@[declareFn(name, b, r)]
op command_fndecl (name : Ident,
                   typeArgs : Option TypeArgs,
                   @[scope(typeArgs)] b : Bindings,
                   @[scope(typeArgs)] r : Type) : Command =>
  "function " name typeArgs b " : " r ";\n";

op command_check (typeArgs : Option TypeArgs,
                  @[scope(typeArgs)] b : Bindings,
                  @[scope(b)] e : bool) : Command =>
  "check " typeArgs b " :: " e ";\n";
#end

/-! ## Accepted

Each program takes the type parameter of `head` or `==` from the result of a
polymorphic function. -/

-- the field of a parametric datatype
#guard_msgs in
def fieldPgm :=
#strata
program TestPolyResult;
datatype Opt (a : Type) { None(), Some(v : a) };
check (r : Opt (Sequence int)) :: head(Opt..v(r)) == 1;
#end

-- a declared polymorphic function
#guard_msgs in
def functionPgm :=
#strata
program TestPolyResult;
function same<a>(x : a) : a;
check (s : Sequence int) :: head(same(s)) == 1;
#end

-- a constructor: `Some(s)` is an `Opt (Sequence int)`
#guard_msgs in
def constructorPgm :=
#strata
program TestPolyResult;
datatype Opt (a : Type) { None(), Some(v : a) };
check (s : Sequence int) :: head(Opt..v(Some(s))) == 1;
#end

-- two type variables, one of them inside a type
#guard_msgs in
def twoVarsPgm :=
#strata
program TestPolyResult;
datatype Pair (a : Type, b : Type) { MkPair(fst : a, snd : b) };
function second<a, b>(p : Pair a (Sequence b)) : b;
check (p : Pair bool (Sequence int)) :: second(p) == 1;
check (p : Pair bool (Sequence int)) :: Pair..snd(p) == Pair..snd(p);
check (p : Pair bool (Sequence int)) :: Pair..fst(p) == true;
#end

-- the argument is at a type variable of the caller
#guard_msgs in
def callerVarPgm :=
#strata
program TestPolyResult;
datatype Opt (a : Type) { None(), Some(v : a) };
check <T> (o : Opt T, t : T) :: t == Opt..v(o);
#end

/-! ## Rejected

With the result type known, a wrong use is reported where it is. -/

/-- error: Expression has type bool when int expected. -/
#guard_msgs in
def mismatchPgm :=
#strata
program TestPolyResult;
datatype Opt (a : Type) { None(), Some(v : a) };
check (r : Opt (Sequence int)) :: head(Opt..v(r)) == true;
#end
