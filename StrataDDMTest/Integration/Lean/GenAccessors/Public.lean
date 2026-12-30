/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataDDM.Integration.Lean

/-!
Accessors generated in a `public section`, for `GenAccessors/Import.lean` to use
from another module, and the edge cases of which arguments get an accessor.
-/

public section

namespace AccessorsPublicD

#dialect
dialect AccessorsPublic;

category Item;
op item (v : Num) : Item => v;

category Stmt;
// `@[unwrap]` in both constructors: an unwrapped accessor.
// `body` is a `Seq` in both: an `Ann (Array _)` accessor.
// `ann` only in `stmtA`: a partial `ann?`, which does not clash with `ann`.
op stmtA (@[unwrap] id : Num, body : Seq Item, ann : Num) : Stmt => "a " id " {" body "}" ann;
op stmtB (@[unwrap] id : Num, body : Seq Item) : Stmt => "b " id " {" body "}";
// No arguments: covered by `ann` and by the partial accessors' `none` case.
op stmtC () : Stmt => "c";
// `n` unwrapped here and wrapped in `stmtE`: no accessor.
op stmtD (@[unwrap] n : Num) : Stmt => "d " n;
op stmtE (n : Num) : Stmt => "e " n;

// `ann` in every constructor would be `Tag.ann`, which the annotation accessor takes: skipped.
category Tag;
op tag (ann : Num) : Tag => "t " ann;

#end

set_option StrataDDM.gen.accessors true in
#strata_gen AccessorsPublic

end AccessorsPublicD

end
