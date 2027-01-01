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

category LocalFn;

@[declareFn(name, b, r)]
op local_fn (name : Ident,
             typeArgs : Option TypeArgs,
             @[scope(typeArgs)] b : Bindings,
             @[scope(typeArgs)] r : Type) : LocalFn =>
  "function " name typeArgs b " : " r ";";

op command_check_local (typeArgs : Option TypeArgs,
                        @[scope(typeArgs)] b : Bindings,
                        @[scope(b)] f : LocalFn,
                        @[scope(f)] e : bool) : Command =>
  "check " typeArgs b " { " f " } :: " e ";\n";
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

-- a type variable of the caller gives way to a type from another argument,
-- in either order
#guard_msgs in
def callerVarOrderPgm :=
#strata
program TestPolyResult;
function pick<a>(x : a, y : a) : a;
check <T> (t : T, s : Sequence int) :: head(pick(t, s)) == 1;
check <T> (t : T, s : Sequence int) :: head(pick(s, t)) == 1;
#end

/-! ## Type variables that no argument fixes

`Nil()` is a list of any element type. Its type has a placeholder for the
element type, not the name `a` from the declaration of `List`, so it fits a
list at a type variable of the caller, whatever its name. -/

#guard_msgs in
def unfixedPgm :=
#strata
program TestPolyResult;
datatype List (a : Type) { Nil(), Cons(hd : a, tl : List a) };
datatype Opt (a : Type) { None(), Some(v : a) };
function same<a>(x : a) : a;
check <b> (xs : List b) :: Nil() == xs;
check <a> (xs : List a) :: xs == Nil();
check <b> (xs : List (List b)) :: Cons(Nil(), xs) == xs;
check <b> (xs : List b) :: same(Nil()) == xs;
check <b> (o : Opt b) :: Opt..v(Some(None())) == o;
#end

-- a later argument fills the placeholder: the list is a `List (Sequence int)`
#guard_msgs in
def filledPgm :=
#strata
program TestPolyResult;
datatype List (a : Type) { Nil(), Cons(hd : a, tl : List a) };
function first<a>(xs : List (List a)) : a;
check (s : List (Sequence int)) :: head(first(Cons(Nil(), Cons(s, Nil())))) == 1;
#end

/-! ## The type parameter an operator infers

When the first argument of `==` leaves part of its type open, the type
parameter of `==` takes that part from the second argument, so the elaborated
tree has no placeholder in either order. -/

#guard_msgs in
def slotPgm :=
#strata
program TestPolyResult;
datatype List (a : Type) { Nil(), Cons(hd : a, tl : List a) };
datatype Opt (a : Type) { None(), Some(v : a) };
check <b> (xs : List b) :: Nil() == xs;
check <b> (xs : List b) :: xs == Nil();
check (n : int) :: Opt..v(None()) == n;
check (s : List (List int)) :: Cons(Nil(), Nil()) == s;
#end

/-- The type parameter of `==` in each `check` of `pgm`. -/
def eqTypeParams (pgm : StrataDDM.Program) : Array StrataDDM.TypeExpr :=
  pgm.commands.filterMap fun (cmd : StrataDDM.Operation) =>
    match (cmd.args[2]? : Option StrataDDM.Arg) with
    | some (.expr (.app _ (.app _ (.app _ (.fn _ f) (.type tp)) _) _)) =>
      if f == q`TestPolyResult.eq then some tp else none
    | _ => none

partial def hasPlaceholder : StrataDDM.TypeExpr → Bool
  | .tvar _ name => name.isEmpty
  | .ident _ _ args | .fvar _ _ args => args.any hasPlaceholder
  | .arrow _ a r => hasPlaceholder a || hasPlaceholder r
  | .bvar .. => false

/-- info: #[false, false, false, false] -/
#guard_msgs in
#eval (eqTypeParams slotPgm).map hasPlaceholder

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

-- two type variables: each result is at its own
/-- error: Expression has type bool when int expected. -/
#guard_msgs in
def twoVarsSecondPgm :=
#strata
program TestPolyResult;
datatype Pair (a : Type, b : Type) { MkPair(fst : a, snd : b) };
function second<a, b>(p : Pair a (Sequence b)) : b;
check (p : Pair bool (Sequence int)) :: second(p) == true;
#end

/-- error: Expression has type int when bool expected. -/
#guard_msgs in
def twoVarsFirstPgm :=
#strata
program TestPolyResult;
datatype Pair (a : Type, b : Type) { MkPair(fst : a, snd : b) };
check (p : Pair bool (Sequence int)) :: Pair..fst(p) == 1;
#end

-- a local polymorphic function: its type variable is not the `U` in scope
#guard_msgs in
def localFunctionPgm :=
#strata
program TestPolyResult;
function pick<a>(x : a, y : a) : a;
check (s : Sequence int) { function same<b>(x : b) : b; } :: head(same(s)) == 1;
check <U>(u : U) { function same<b>(x : b) : b; } :: pick(same(u), u) == u;
check <U>(u : U) { function same<b>(x : b) : b; } :: pick(u, same(u)) == u;
#end

/-! ## Arguments that disagree

Two arguments that give a type variable different types are reported at the
later one, in either order. -/

/--
error: Type variable a is Sequence bool for an earlier argument and Sequence int here.
-/
#guard_msgs in
def conflictPgm :=
#strata
program TestPolyResult;
function pick<a>(x : a, y : a) : a;
check (s : Sequence int, t : Sequence bool) :: head(pick(t, s)) == true;
#end

/--
error: Type variable a is Sequence int for an earlier argument and Sequence bool here.
-/
#guard_msgs in
def conflictSwappedPgm :=
#strata
program TestPolyResult;
function pick<a>(x : a, y : a) : a;
check (s : Sequence int, t : Sequence bool) :: head(pick(s, t)) == true;
#end

-- a constructor: the head is not an element of the tail
/--
error: Type variable a is bool for an earlier argument and int here.
-/
#guard_msgs in
def conflictConstructorPgm :=
#strata
program TestPolyResult;
datatype List (a : Type) { Nil(), Cons(hd : a, tl : List a) };
check (xs : List int) :: Cons(true, xs) == xs;
#end
