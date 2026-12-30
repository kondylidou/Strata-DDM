/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataDDM.Integration.Lean

/-!
Tests for the accessors `#strata_gen` generates with `StrataDDM.gen.accessors`.
-/

namespace AccessorsD

#dialect
dialect Accessors;

category Label;
op mk_Label (v : Str) : Label => "label " v;

category Stmt;
op assign (label : Option Label, lhs : Ident, rhs : Num) : Stmt => label lhs " := " rhs ";";
op jump (label : Option Label, target : Ident) : Stmt => label "goto " target ";";
op skip (label : Option Label, lhs : Num) : Stmt => label "skip " lhs ";";

#end

set_option StrataDDM.gen.accessors true in
#strata_gen Accessors

/-- info: @Label.v : {α : Type} → Label α → StrataDDM.Ann String α -/
#guard_msgs in #check @Label.v

-- Every constructor has `label`, with one type: a total accessor.
/-- info: @Stmt.label : {α : Type} → Stmt α → StrataDDM.Ann (Option (Label α)) α -/
#guard_msgs in #check @Stmt.label

-- Only `jump` has `target`: a partial accessor.
/-- info: @Stmt.target? : {α : Type} → Stmt α → Option (StrataDDM.Ann String α) -/
#guard_msgs in #check @Stmt.target?

/-- info: @Stmt.ann : {α : Type} → Stmt α → α -/
#guard_msgs in #check @Stmt.ann

-- `lhs` is an identifier in `assign` and a number in `skip`: no accessor.
/-- error: Unknown constant `_private.StrataDDMTest.Integration.Lean.GenAccessors.0.AccessorsD.Stmt.lhs` -/
#guard_msgs in #check @Stmt.lhs
/-- error: Unknown constant `_private.StrataDDMTest.Integration.Lean.GenAccessors.0.AccessorsD.Stmt.lhs?` -/
#guard_msgs in #check @Stmt.lhs?

example : (Stmt.jump () ⟨(), none⟩ ⟨(), "l"⟩).target? = some ⟨(), "l"⟩ := rfl
example : (Stmt.skip () ⟨(), none⟩ ⟨(), 3⟩).target? = none := rfl
example : (Stmt.skip (7 : Nat) ⟨8, none⟩ ⟨9, 3⟩).ann = 7 := rfl
example (a : Nat) (l : StrataDDM.Ann (Option (Label Nat)) Nat) (t : StrataDDM.Ann String Nat) :
    (Stmt.jump a l t).label = l := by simp [Stmt.label]

end AccessorsD

namespace AccessorsTraceD

#dialect
dialect AccessorsTrace;

category Item;
// `label` is in every constructor with one type, but the constructor `label` takes `Item.label`.
op label (label : Ident, v : Num, w : Num, @[unwrap] u : Num) : Item => "label " label v w u;
// `v` is a number in `label` and a string in `str`; `u` is unwrapped in `label` only.
op str (label : Ident, v : Str, w : Num, u : Num) : Item => "str " label v w u;

category Tag;
// The constructor `ann` takes `Tag.ann`.
op ann (n : Num) : Tag => "ann " n;

#end

-- An earlier public declaration takes `Item.w`, which `#strata_gen` would declare private.
public def Item.w : Nat := 0

-- With the trace on, each skipped accessor says why.
/--
trace: [StrataDDM.generator] Generating Tag
---
trace: [StrataDDM.generator] Generating Tag.toAst
---
trace: [StrataDDM.generator] Generating Tag.ofAst
---
trace: [StrataDDM.generator] no accessor Tag.ann: the name is already taken
---
trace: [StrataDDM.generator] Generating Item
---
trace: [StrataDDM.generator] Generating Item.toAst
---
trace: [StrataDDM.generator] Generating Item.ofAst
---
trace: [StrataDDM.generator] ✅️ Declarations group: [AccessorsTrace.Tag]
[StrataDDM.generator] ✅️ Declarations group: [AccessorsTrace.Item]
  [StrataDDM.generator] no accessor Item.label: the name is already taken
  [StrataDDM.generator] no accessor for argument v of Item: its category differs between constructors: label : Init.Num, str : Init.Str
  [StrataDDM.generator] no accessor Item.w: the name is already taken
  [StrataDDM.generator] no accessor for argument u of Item: whether it is @[unwrap]ped differs between constructors: label : Init.Num (unwrapped), str : Init.Num
-/
#guard_msgs in
set_option trace.StrataDDM.generator true in
set_option StrataDDM.gen.accessors true in
#strata_gen AccessorsTrace

/-- info: @Tag.n : {α : Type} → Tag α → StrataDDM.Ann Nat α -/
#guard_msgs in #check @Tag.n

end AccessorsTraceD

namespace AccessorsExprTraceD

#dialect
dialect AccessorsExprTrace;
op cmd (tp : Type, a : tp, t : TypeP) : Command => "cmd " a t;
category Empty;
#end

-- `Expr`, `Type` and `TypeP` have builtin constructors and `Empty` has none, so they get no accessors; the trace says
-- so.
/--
trace: [StrataDDM.generator] Generating Expr
---
trace: [StrataDDM.generator] Generating Expr.toAst
---
trace: [StrataDDM.generator] Generating Expr.ofAst
---
trace: [StrataDDM.generator] Generating AccessorsExprTraceType
---
trace: [StrataDDM.generator] Generating AccessorsExprTraceType.toAst
---
trace: [StrataDDM.generator] Generating AccessorsExprTraceType.ofAst
---
trace: [StrataDDM.generator] Generating TypeP
---
trace: [StrataDDM.generator] Generating TypeP.toAst
---
trace: [StrataDDM.generator] Generating TypeP.ofAst
---
trace: [StrataDDM.generator] Generating Empty
---
trace: [StrataDDM.generator] Generating Empty.toAst
---
trace: [StrataDDM.generator] Generating Empty.ofAst
---
trace: [StrataDDM.generator] Generating Command
---
trace: [StrataDDM.generator] Generating Command.toAst
---
trace: [StrataDDM.generator] Generating Command.ofAst
---
trace: [StrataDDM.generator] ✅️ Declarations group: [Init.Expr]
  [StrataDDM.generator] no accessors for Init.Expr: it has builtin constructors
[StrataDDM.generator] ✅️ Declarations group: [Init.Type]
  [StrataDDM.generator] no accessors for Init.Type: it has builtin constructors
[StrataDDM.generator] ✅️ Declarations group: [Init.TypeP]
  [StrataDDM.generator] no accessors for Init.TypeP: it has builtin constructors
[StrataDDM.generator] ✅️ Declarations group: [AccessorsExprTrace.Empty]
  [StrataDDM.generator] no accessors for AccessorsExprTrace.Empty: it has no constructors
[StrataDDM.generator] ✅️ Declarations group: [Init.Command]
-/
#guard_msgs in
set_option trace.StrataDDM.generator true in
set_option StrataDDM.gen.accessors true in
#strata_gen AccessorsExprTrace

end AccessorsExprTraceD

namespace AccessorsEraseD

#dialect
dialect AccessorsErase;
category S;
op a (erase : Num) : S => "a " erase;
#end

-- With `eraseAnn` too, `mapAnn` and `erase` are generated first, so they keep their names and the accessor for the
-- argument `erase` is skipped.
set_option StrataDDM.gen.eraseAnn true in
set_option StrataDDM.gen.accessors true in
#strata_gen AccessorsErase

/-- info: @S.erase : {α : Type} → S α → S Unit -/
#guard_msgs in #check @S.erase
/-- info: @S.ann : {α : Type} → S α → α -/
#guard_msgs in #check @S.ann
/-- info: @S.mapAnn : {α β : Type} → (α → β) → S α → S β -/
#guard_msgs in #check @S.mapAnn

end AccessorsEraseD

namespace NoAccessorsD

#dialect
dialect NoAccessors;
category Label;
op mk_Label (v : Str) : Label => "label " v;
#end

-- Off by default.
#strata_gen NoAccessors

/-- error: Unknown constant `_private.StrataDDMTest.Integration.Lean.GenAccessors.0.NoAccessorsD.Label.v` -/
#guard_msgs in #check @Label.v

end NoAccessorsD
