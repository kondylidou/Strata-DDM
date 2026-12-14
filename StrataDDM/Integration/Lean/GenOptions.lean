/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Lean.Data.Options

/-!
The options of `#strata_gen`, set with `set_option` around the command.
-/

/-- Opt-in: `#strata_gen` also generates `T.mapAnn` and `T.erase` for each category. -/
public register_option StrataDDM.gen.eraseAnn : Bool := {
  defValue := false
  descr := "`#strata_gen` also generates, for each category type `T`, functions over its annotations: a total \
    `T.mapAnn (f : α → β) : T α → T β` that maps every annotation, and `T.erase : T α → T Unit`."
}

/-- Opt-in: `#strata_gen` also generates named accessors for each category's
constructor arguments (`T.x`, `T.x?`) and its annotation (`T.ann`). -/
public register_option StrataDDM.gen.accessors : Bool := {
  defValue := false
  descr := "`#strata_gen` also generates, for each category type `T`, named accessors: `T.ann` for its annotation, \
    `T.x` for an argument `x` every constructor has, and `T.x?` for one only some have; none for an argument whose \
    category or `@[unwrap]` differs between constructors, or whose name is taken."
}
