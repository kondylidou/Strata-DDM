/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataDDM.AST.Lemmas
import all StrataDDM.Ion
import StrataDDM.Integration.Lean
import StrataDDM.Elab
import StrataDDM.Elab.LoadedDialects

/-!
# String literals of the `Init.UStr` category

The literal syntax of `UStrLit` for its five carriers: printing, parsing back, staying distinct,
the parse errors, the `Init.Str` category next to it, Ion and the generated Lean AST.
-/

namespace StrataDDM.UStrLitTests

open StrataDDM

#dialect
dialect TestUStr;
op ustr (s : UStr) : Command => "ustr " s ";\n";
op str (s : Str) : Command => "str " s ";\n";
op tag (n : Ident, s : Str) : Command => n s ";\n";
op utag (n : Ident, s : UStr) : Command => "u " n s ";\n";
category Pre;
op preKw (n : Ident) : Pre => "k " n;
op wrap (p : Pre, s : UStr) : Command => "w " p s ";\n";
category Mark;
op mark : Mark => "!";
op opt (n : Ident, m : Option Mark, s : UStr) : Command => "o " n m s ";\n";
op ind (n : Ident, s : UStr) : Command => "i" indent(2, " " n s) ";\n";
op sq (n : Ident, ss : Seq UStr) : Command => "s " n ss ";\n";
#end

-- Two commands: one that ends in a name, and one that starts with a string literal.
#dialect
dialect TestUStrCmd;
op cn (n : Ident) : Command => "c " n;
op cs (s : UStr) : Command => s ";\n";
#end

namespace TestUStr
#strata_gen TestUStr
end TestUStr

private def lit (k : StrKind) (es : List Nat) : UStrLit := ⟨k, es.toArray⟩

/-- The elements code points `cps` contribute in carrier `k`. -/
private def encode (k : StrKind) (cps : List Nat) : UStrLit :=
  ⟨k, cps.toArray.flatMap fun c => match k with
    | .u16 => UStrLit.utf16Units c
    | .u8 => UStrLit.utf8Bytes c
    | _ => #[c]⟩

/-- The code points of `s`. -/
private def cps (s : String) : List Nat := s.toList.map Char.toNat

/-- The acceptance cases: values that must print, parse back to themselves and stay distinct. -/
private def acceptance : List UStrLit :=
  [ lit .cp [0xD800],                               -- a lone surrogate
    lit .cp [0x5C, 0x75, 0x64, 0x38, 0x30, 0x30],   -- the text `\ud800`
    lit .cp [0xD83D, 0xDE00],                       -- two surrogates, not a pair in `cp`
    lit .cp [0x1F600],                              -- 😀
    lit .u16 [0xD83D, 0xDE00],                      -- 😀 as UTF-16
    lit .u16 [0xDE00, 0xD83D],                      -- the same units, out of order
    lit .u8 [0xE9],                                 -- a lone Latin-1 byte
    lit .u8 [0xED, 0xA0, 0x80],                     -- the generalized UTF-8 of U+D800
    lit .u8 [0xC0, 0x80] ] ++                       -- an overlong NUL
  -- In every carrier: NUL, `"`, `\`, U+202E (right-to-left override), tab, the text `#end`,
  -- and the empty string. For `u8`, U+202E is its UTF-8 encoding.
  StrKind.all.toList.flatMap fun k =>
    [[0], [0x22], [0x5C], [0x202E], [0x9], cps "#end", []].map (encode k)

-- Each case and its canonical and ASCII spellings.
/--
info: cp"\u{d800}"  cp"\u{d800}"
cp"\\ud800"  cp"\\ud800"
cp"\u{d83d}\u{de00}"  cp"\u{d83d}\u{de00}"
cp"😀"  cp"\u{1f600}"
u16"😀"  u16"\u{1f600}"
u16"\u{de00}\u{d83d}"  u16"\u{de00}\u{d83d}"
u8"\x{e9}"  u8"\x{e9}"
u8"\x{ed}\x{a0}\x{80}"  u8"\x{ed}\x{a0}\x{80}"
u8"\x{c0}\x{80}"  u8"\x{c0}\x{80}"
"\0"  "\0"
"\""  "\""
"\\"  "\\"
"\u{202e}"  "\u{202e}"
"\t"  "\t"
"\u{23}end"  "\u{23}end"
""  ""
cp"\0"  cp"\0"
cp"\""  cp"\""
cp"\\"  cp"\\"
cp"\u{202e}"  cp"\u{202e}"
cp"\t"  cp"\t"
cp"\u{23}end"  cp"\u{23}end"
cp""  cp""
u8"\0"  u8"\0"
u8"\""  u8"\""
u8"\\"  u8"\\"
u8"\u{202e}"  u8"\u{202e}"
u8"\t"  u8"\t"
u8"\u{23}end"  u8"\u{23}end"
u8""  u8""
u16"\0"  u16"\0"
u16"\""  u16"\""
u16"\\"  u16"\\"
u16"\u{202e}"  u16"\u{202e}"
u16"\t"  u16"\t"
u16"\u{23}end"  u16"\u{23}end"
u16""  u16""
u32"\0"  u32"\0"
u32"\""  u32"\""
u32"\\"  u32"\\"
u32"\u{202e}"  u32"\u{202e}"
u32"\t"  u32"\t"
u32"\u{23}end"  u32"\u{23}end"
u32""  u32""
-/
#guard_msgs in
#eval acceptance.forM fun v => IO.println s!"{v.format}  {v.formatAscii}"

-- Both spellings parse back to the value.
#guard acceptance.all fun v => (UStrLit.decode v.format).toOption == some v
#guard acceptance.all fun v => (UStrLit.decode v.formatAscii).toOption == some v

-- The cases are distinct values, and so are their spellings.
#guard acceptance.eraseDups.length == acceptance.length
#guard (acceptance.map (·.format)).eraseDups.length == acceptance.length

-- The two spellings of 😀 in `u16` are the same units.
#guard (UStrLit.decode "u16\"😀\"").toOption == some (lit .u16 [0xD83D, 0xDE00])
#guard (UStrLit.decode "u16\"\\u{D83D}\\u{DE00}\"").toOption == some (lit .u16 [0xD83D, 0xDE00])
-- In `cp`, `\u{D83D}\u{DE00}` is two surrogates, not 😀.
#guard (UStrLit.decode "cp\"\\u{D83D}\\u{DE00}\"").toOption == some (lit .cp [0xD83D, 0xDE00])
#guard (UStrLit.decode "cp\"😀\"").toOption == some (lit .cp [0x1F600])
-- `é` in `u8` is its two bytes, distinct from the lone byte `\x{e9}`.
#guard (UStrLit.decode "u8\"é\"").toOption == some (lit .u8 [0xC3, 0xA9])
#guard (UStrLit.decode "u8\"\\u{e9}\"").toOption == some (lit .u8 [0xC3, 0xA9])
-- `\x{h}` is one unit; `\u{h}` a code point.
#guard (UStrLit.decode "u16\"\\x{d83d}\"").toOption == some (lit .u16 [0xD83D])
#guard (UStrLit.decode "u32\"\\x{ffffffff}\\u{10ffff}\"").toOption ==
  some (lit .u32 [0xFFFFFFFF, 0x10FFFF])
#guard (UStrLit.decode "\"\\x{2ffff}\"").toOption == some (lit .smt [0x2FFFF])
-- The escapes are the same elements in every carrier.
#guard StrKind.all.all fun k =>
  (UStrLit.decode (k.litPrefix ++ "\"\\\\\\\"\\n\\r\\t\\0\"")).toOption ==
    some (lit k [0x5C, 0x22, 0x0A, 0x0D, 0x09, 0x00])

-- `u32` units that are no code point, and surrogates, print as `\x{…}`.
#guard (lit .u32 [0xD800, 0x110000, 0x41]).format == "u32\"\\x{d800}\\x{110000}A\""
-- A combining mark prints as itself only after a character it can attach to.
#guard (lit .cp [0x301, 0x65, 0x301]).format == "cp\"\\u{301}e\u0301\""
-- A well-formed UTF-8 run prints as text in `u8`, other bytes as `\x{…}`.
#guard (lit .u8 [0xC3, 0xA9, 0xFF, 0x41]).format == "u8\"é\\x{ff}A\""

/-! ## A sweep of every carrier

Printing then parsing gives back the value, for both printers, on: each element below `0x100`
alone, the edges of each carrier (the surrogate range, the planes, the last element), all of
these edges in one literal, and for `u8` every two-byte sequence of a lead byte and a
continuation byte (`0xC0`-`0xFF` then `0x80`-`0xBF`), well-formed or not. -/

private def edges : List Nat :=
  [0x7F, 0x80, 0xFF, 0x100, 0x7FF, 0x800, 0xD7FF, 0xD800, 0xDBFF, 0xDC00, 0xDFFF, 0xE000,
   0xFFFF, 0x10000, 0x2FFFF, 0x30000, 0x10FFFF, 0x110000, 0xFFFFFFFF]

private def sweep : List UStrLit :=
  (StrKind.all.toList.flatMap fun k =>
    let es := edges.filter (· < k.bound)
    (List.range 0x100).map (lit k [·]) ++ es.map (lit k [·]) ++ [lit k es]) ++
  ((List.range 0x40).flatMap fun i => (List.range 0x40).map fun j =>
    lit .u8 [0xC0 + i, 0x80 + j])

#guard sweep.all fun v => (UStrLit.decode v.format).toOption == some v
#guard sweep.all fun v => (UStrLit.decode v.formatAscii).toOption == some v

-- The first element past each carrier is refused, both as `\x{h}` and, where `h` is a code
-- point, as `\u{h}`: no literal is truncated or replaced to fit its carrier.
#guard StrKind.all.all fun k =>
  let h := String.ofList (Nat.toDigits 16 k.bound)
  (UStrLit.decode (k.litPrefix ++ "\"\\x{" ++ h ++ "}\"")).isOk == false
#guard [StrKind.smt, .cp].all fun k =>
  let h := String.ofList (Nat.toDigits 16 k.bound)
  (UStrLit.decode (k.litPrefix ++ "\"\\u{" ++ h ++ "}\"")).isOk == false
#guard StrKind.all.all fun k =>
  (UStrLit.decode (k.litPrefix ++ "\"\\u{110000}\"")).isOk == false
-- Malformed escapes are refused in every carrier.
#guard StrKind.all.all fun k =>
  ["\"\\x{}\"", "\"\\u{}\"", "\"\\x{g}\"", "\"\\u{1234567}\"", "\"\\x{123456789}\"", "\"\\x{41\"",
   "\"\\q\""].all fun body => (UStrLit.decode (k.litPrefix ++ body)).isOk == false

/-! ## Parsing through the DDM -/

private def loaded : Elab.LoadedDialects := .ofDialects! #[initDialect, TestUStr]

/-- Parse a `TestUStr` program, or its parse errors. -/
private def parse (text : String) : IO (Except String Program) := do
  try
    return .ok (← Elab.parseStrataProgramFromDialect loaded "TestUStr"
      (Parser.stringInputContext "<ustr-test>" text))
  catch e => return .error (toString e)

/-- The `UStr` arguments of a program's commands. -/
private def ustrArgs (p : Program) : List UStrLit :=
  p.commands.toList.filterMap fun c =>
    match c.args with
    | #[.ustrlit _ kind elems] => some { kind, elems }
    | _ => none

-- Each acceptance case, printed into a program, parses back to itself, and the program prints
-- back to the same text.
/-- info: true -/
#guard_msgs in
#eval do
  let body := String.join (acceptance.map fun (v : UStrLit) => s!"ustr {v.format};\n")
  match ← parse body with
  | .error e => IO.println e
  | .ok p => IO.println (ustrArgs p == acceptance && p.toString == "program TestUStr;\n" ++ body)

-- The literals of a `#strata` block.
def literalsPgm := #strata
program TestUStr;
ustr "a\u{d800}b";
ustr cp"\u{d800}";
ustr cp"\\ud800";
ustr u16"😀";
ustr u16"\u{D83D}\u{DE00}";
ustr u8"\x{e9}é";
ustr u32"\x{FFFFFFFF}";
ustr "\u{23}end";
ustr "";
str "lean \x41\u0042";
#end

/--
info: program TestUStr;
ustr "a\u{d800}b";
ustr cp"\u{d800}";
ustr cp"\\ud800";
ustr u16"😀";
ustr u16"😀";
ustr u8"\x{e9}é";
ustr u32"\x{ffffffff}";
ustr "\u{23}end";
ustr "";
str "lean AB";
-/
#guard_msgs in
#eval IO.println literalsPgm.program.toString

#guard ustrArgs literalsPgm.program ==
  [ lit .smt [0x61, 0xD800, 0x62], lit .cp [0xD800], lit .cp (cps "\\ud800"),
    lit .u16 [0xD83D, 0xDE00], lit .u16 [0xD83D, 0xDE00], lit .u8 [0xE9, 0xC3, 0xA9],
    lit .u32 [0xFFFFFFFF], lit .smt (cps "#end"), lit .smt [] ]

-- The ASCII printer.
/--
info: program TestUStr;
ustr u16"\u{1f600}";
ustr u8"\x{e9}\u{e9}";
-/
#guard_msgs in
#eval do
  match ← parse "ustr u16\"😀\"; ustr u8\"\\x{e9}é\";" with
  | .error e => IO.println e
  | .ok p => IO.println (p.toString { asciiStringLiterals := true })

/-! ## Parse errors

Each error points at the offending piece of the literal (line:column). -/

private def parseError (text : String) : IO Unit := do
  match ← parse text with
  | .error e => IO.print e
  | .ok _ => IO.println "parsed"

/--
info: Parse errors:
  1:7: unknown escape sequence '\q' in a string literal
-/
#guard_msgs in
#eval parseError "ustr \"a\\qb\";"

-- Raw control characters, which Lean's string syntax takes, are read as themselves, and a gap
-- (`\`, a line break, then white space) stands for nothing, as in Lean.
#guard (UStrLit.decode "\"a\tb\nc\x01\"").toOption ==
  some (lit .smt [0x61, 0x09, 0x62, 0x0A, 0x63, 0x01])
#guard (UStrLit.decode "\"a\\\n   b\"").toOption == some (lit .smt [0x61, 0x62])
#guard (UStrLit.decode "\"a\\\r\n\t\n b\"").toOption == some (lit .smt [0x61, 0x62])
#guard (UStrLit.decode "u8\"a\\\n\\\n b\"").toOption == some (lit .u8 [0x61, 0x62])
#guard (UStrLit.decode "\"a\\\n\"").toOption == some (lit .smt [0x61])
-- The printer writes neither.
#guard (lit .smt [0x09, 0x0A, 0x01]).format == "\"\\t\\n\\u{1}\""

/--
info: Parse errors:
  1:8: \u{110000} is above the largest code point U+10FFFF
-/
#guard_msgs in
#eval parseError "ustr cp\"\\u{110000}\";"

/--
info: Parse errors:
  1:8: \x{100} does not fit in one unit of a u8 literal, whose largest unit is 0xff
-/
#guard_msgs in
#eval parseError "ustr u8\"\\x{100}\";"

/--
info: Parse errors:
  1:6: U+30000 is outside the SMT-LIB string alphabet, which stops below 0x30000
-/
#guard_msgs in
#eval parseError "ustr \"\\u{30000}\";"

/--
info: Parse errors:
  1:6: U+30000 is outside the SMT-LIB string alphabet, which stops below 0x30000
-/
#guard_msgs in
#eval parseError ("ustr \"" ++ String.singleton (Char.ofNat 0x30000) ++ "\";")

/--
info: Parse errors:
  1:6: \x{30000} is outside the SMT-LIB string alphabet, which stops below 0x30000
-/
#guard_msgs in
#eval parseError "ustr \"\\x{30000}\";"

/--
info: Parse errors:
  1:6: \x{110000} is outside the SMT-LIB string alphabet, which stops below 0x30000
-/
#guard_msgs in
#eval parseError "ustr \"\\x{110000}\";"

/--
info: Parse errors:
  1:8: U+D800 is a surrogate, which has no UTF-8 encoding
-/
#guard_msgs in
#eval parseError "ustr u8\"\\u{D800}\";"

/--
info: Parse errors:
  1:6: \u must be followed by '{', hex digits and '}', or by exactly 4 hex digits
-/
#guard_msgs in
#eval parseError "ustr \"\\u004\";"

-- The fixed-width forms of Lean's string syntax read too: `\xHH`, `\uHHHH` and `\'`.
#guard (UStrLit.decode "\"\\xa0rate\"").toOption.map (·.elems) ==
  some #[0xA0, 0x72, 0x61, 0x74, 0x65]
#guard (UStrLit.decode "\"\\u0041\\u00e9\"").toOption.map (·.elems) == some #[0x41, 0xE9]
#guard (UStrLit.decode "\"\\'\"").toOption.map (·.elems) == some #[0x27]
#guard (UStrLit.decode "u8\"\\xe9\"").toOption.map (·.elems) == some #[0xE9]
-- A fixed-width `\uHHHH` naming a surrogate is that surrogate. Lean's own decoder, which
-- `Init.Str` uses, reads it as U+0000, as it has no character for a surrogate.
#guard (UStrLit.decode "\"\\uD800\"").toOption.map (·.elems) == some #[0xD800]
#guard (Lean.Syntax.decodeStrLit "\"\\uD800\"") == some "\x00"

-- Text in Lean's string syntax reads as the same value in both categories: each `Init.Str`
-- literal below has as code points the elements of the same text read as an unprefixed
-- `Init.UStr` literal.
/-- info: true -/
#guard_msgs in
#eval do
  let olds := ["\"\\x41\\u00e9\"", "\"\\'\"", "\"a\\tb\\n\\r\\\\\\\"\"", "\"\\x7f\\u2028\"",
    "\"plain text\"", "\"😀\"", "\"raw\ttab\"", "\"two\nlines\"", "\"a gap \\\n    here\""]
  let body := String.join (olds.map fun o => s!"str {o};\nustr {o};\n")
  match ← parse body with
  | .error e => IO.println e
  | .ok p =>
    let strs := p.commands.toList.filterMap fun (c : Operation) =>
      match c.args with
      | #[.strlit _ s] => some (UStrLit.mk .smt (s.toList.toArray.map Char.toNat))
      | _ => none
    IO.println (strs.length == olds.length && strs == ustrArgs p)

/--
info: Parse errors:
  1:5: unterminated string literal
-/
#guard_msgs in
#eval parseError "ustr \"abc\\\";"

-- A prefix is part of the literal only when the quote follows it immediately.
/--
info: Parse errors:
  1:4: unexpected identifier; expected string literal
-/
#guard_msgs in
#eval parseError "ustr u8 \"a\";"

-- A name followed by a string literal prints with a space between them, so the text reads back
-- as the name and the literal: written together, `u8` and `"a"` would read as one prefixed
-- literal, and `x` and `cp"e"` as the name `xcp` and an unprefixed literal. The name may end in
-- any character the lexer takes in a name (`x?`), and the two may be separated by the boundary of
-- a nested operation, an absent option, an indented block or the start of a sequence.
/--
info: program TestUStr;
u8 "a";
cp "b";
x "c";
u u16 "d";
u y "e";
u x cp"e";
u x? cp"e";
w k x cp"e";
o x cp"e";
i x cp"e";
s x cp"e";
-/
#guard_msgs in
#eval do
  match ← parse ("u8 \"a\"; cp \"b\"; x\"c\"; u u16 \"d\"; u y \"e\"; u x cp\"e\"; " ++
      "u x? cp\"e\"; w k x cp\"e\"; o x cp\"e\"; i x cp\"e\"; s x cp\"e\";") with
  | .error e => IO.println e
  | .ok p =>
    IO.print p.toString
    match ← parse (p.toString.drop "program TestUStr;\n".length).toString with
    | .error e => IO.println e
    | .ok q => unless q.toString == p.toString do IO.println "does not read back"

/-- Parse a `TestUStrCmd` program, or its parse errors. -/
private def parseCmd (text : String) : IO (Except String Program) := do
  try
    return .ok (← Elab.parseStrataProgramFromDialect (.ofDialects! #[initDialect, TestUStrCmd])
      "TestUStrCmd" (Parser.stringInputContext "<ustr-cmd-test>" text))
  catch e => return .error (toString e)

-- The same holds between two commands: one that ends in a name and one that starts with a
-- literal.
/--
info: program TestUStrCmd;
c x cp"e";
c x? u8"f";
c u8 "g";
-/
#guard_msgs in
#eval do
  match ← parseCmd "c x cp\"e\"; c x? u8\"f\"; c u8 \"g\";" with
  | .error e => IO.println e
  | .ok p =>
    IO.print p.toString
    match ← parseCmd (p.toString.drop "program TestUStrCmd;\n".length).toString with
    | .error e => IO.println e
    | .ok q => unless q.toString == p.toString do IO.println "does not read back"

/-! ## `Init.Str` is unchanged

It keeps Lean's escapes and its `String` value, and takes no prefix. -/

/-- info: ["A\x00B"] -/
#guard_msgs in
#eval do
  match ← parse "str \"\\x41\\x00\\u0042\";" with
  | .error e => IO.println e
  | .ok p => IO.println (repr (p.commands.toList.filterMap fun (c : Operation) =>
      match c.args with
      | #[.strlit _ s] => some s
      | _ => none))

/--
info: Parse errors:
  1:4: a string literal with a prefix is not allowed here
-/
#guard_msgs in
#eval parseError "str cp\"a\";"

/--
info: Parse errors:
  1:4: invalid escape sequence in string literal
-/
#guard_msgs in
#eval parseError "str \"\\u{41}\";"

/-! ## Ion

A `UStr` argument is written `(ustrlit ann kind [e₀, e₁, …])`. -/

private def ionRoundTrip (p : Program) : Bool :=
  match Program.fromIon p.dialects p.dialect p.toIon with
  | .error msg => @panic _ ⟨false⟩ msg
  | .ok res => res == p

#guard ionRoundTrip literalsPgm.program

-- Every acceptance case survives Ion.
/-- info: true -/
#guard_msgs in
#eval do
  let body := String.join (acceptance.map fun (v : UStrLit) => s!"ustr {v.format};\n")
  match ← parse body with
  | .error e => IO.println e
  | .ok p => IO.println (ionRoundTrip p && ustrArgs p == acceptance)

/-! ## The generated Lean AST

`#strata_gen` gives an `Init.UStr` argument the Lean type `UStrLit`. -/

#guard literalsPgm.program.commands.all fun c =>
  match TestUStr.Command.ofAst c with
  | .ok g => g.toAst == c
  | .error _ => false

#guard match TestUStr.Command.ofAst literalsPgm.program.commands[0]! with
  | .ok (.ustr _ s) => s.val == lit .smt [0x61, 0xD800, 0x62]
  | _ => false

end StrataDDM.UStrLitTests
