/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataDDMTest.Integration.Lean.GenAccessors.Public

/-!
Accessors generated in another module unfold here: they are exposed.
-/

namespace AccessorsPublicD

/-- info: @Stmt.id? : {α : Type} → Stmt α → Option Nat -/
#guard_msgs in #check @Stmt.id?

/-- info: @Stmt.body? : {α : Type} → Stmt α → Option (StrataDDM.Ann (Array (Item α)) α) -/
#guard_msgs in #check @Stmt.body?

/-- error: Unknown constant `AccessorsPublicD.Stmt.n?` -/
#guard_msgs in #check @Stmt.n?

/-- info: @Stmt.ann? : {α : Type} → Stmt α → Option (StrataDDM.Ann Nat α) -/
#guard_msgs in #check @Stmt.ann?

-- The annotation, not the argument.
/-- info: @Tag.ann : {α : Type} → Tag α → α -/
#guard_msgs in #check @Tag.ann

example : (Stmt.stmtB (3 : Nat) 7 ⟨4, #[]⟩).id? = some 7 := rfl
example : (Stmt.stmtC (5 : Nat)).id? = none := rfl
example : (Stmt.stmtC (5 : Nat)).ann = 5 := rfl
example (a : Nat) : (Stmt.stmtC a).ann = a := by simp [Stmt.ann]
example : (Stmt.stmtA (1 : Nat) 2 ⟨3, #[]⟩ ⟨4, 9⟩).ann = 1 := by decide

end AccessorsPublicD
