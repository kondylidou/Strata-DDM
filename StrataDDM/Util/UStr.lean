/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

/-!
# String literals over a carrier

A `UStrLit` is the value of a string literal of the `Init.UStr` category: a carrier tag
(`StrKind`) and the list of the carrier's elements, as naturals. Unlike a Lean `String`, it can
hold any element of its carrier, lone surrogates included.

## Concrete syntax

```
literal ::= prefix? '"' piece* '"'
prefix  ::= 'cp' | 'u8' | 'u16' | 'u32'            -- immediately before the quote
piece   ::= any scalar value except '"' and '\'
          | '\u{' hex{1,6} '}'     -- a code point 0..0x10FFFF, surrogates included
          | '\x{' hex{1,8} '}'     -- one raw unit of the carrier
          | '\\' | '\"' | '\n' | '\r' | '\t' | '\0'
          | '\' newline white*    -- a gap, which stands for nothing
```

The fixed-width `\uHHHH`, `\xHH` and `\'` of Lean's string syntax are read too, as are raw
control characters and gaps, so a literal written for `Init.Str` keeps its value, except that
`\uHHHH` naming a surrogate is that surrogate, which Lean reads as U+0000. The printer never
writes these forms.

In every dialect, `cp"`, `u8"`, `u16"` and `u32"` start a prefixed literal: a name spelled like a
prefix that is followed by a string literal must be separated from it by a space, which the
printer writes.

An unprefixed literal is an SMT-LIB string (`StrKind.smt`). The value of a literal is the
concatenation of the elements of its pieces:

* a character or `\u{c}` is `[c]` for `smt`, `cp` and `u32` (`smt` rejects `c ≥ 0x30000`), its
  UTF-16 units for `u16` (a surrogate code point is its own unit), and its UTF-8 bytes for `u8`
  (where a surrogate is an error);
* `\x{h}` is `[h]`, and `h` must fit the carrier: at most `0xff` for `u8`, `0xffff` for `u16`,
  `0xffffffff` for `u32`, `0x10ffff` for `cp`, and below `0x30000` for `smt`;
* the escapes `\\ \" \n \r \t \0` are `0x5C 0x22 0x0A 0x0D 0x09 0x00` in every carrier.

No normalization is applied.

## Printing

`UStrLit.format` gives each value one spelling, and `decode (format v) = v` for every valid `v`:

* the named escapes spell `0x5C 0x22 0x0A 0x0D 0x09 0x00`;
* a code point that `isPrintable` accepts prints as itself, every other one as `\u{h}` (lowercase
  hex, no leading zeros);
* for `u32`, an element above `0x10FFFF` or a surrogate prints as `\x{h}`;
* for `u16`, the units are read as UTF-16: a well-formed pair prints as its code point and a lone
  surrogate as `\u{h}`, which parses back to the same unit;
* for `u8`, each maximal well-formed UTF-8 sequence prints as its code point and every other
  byte as `\x{h}`;
* the `#` of an occurrence of `#end` prints as `\u{23}`, so a printed literal never ends a
  `#strata ... #end` block.

`UStrLit.formatAscii` escapes, in addition, every code point outside `0x20`-`0x7E`.
-/

public section
namespace StrataDDM

/-- The carrier a string literal denotes elements of. -/
inductive StrKind where
  /-- SMT-LIB strings: code points below `0x30000`, surrogates included. Unprefixed. -/
  | smt
  /-- Code points below `0x110000`, surrogates included. Prefix `cp`. -/
  | cp
  /-- Bytes. Prefix `u8`. -/
  | u8
  /-- UTF-16 code units. Prefix `u16`. -/
  | u16
  /-- 32-bit units. Prefix `u32`. -/
  | u32
  deriving DecidableEq, Inhabited, Repr, Hashable

namespace StrKind

def all : Array StrKind := #[.smt, .cp, .u8, .u16, .u32]

/-- The prefix written before the opening quote (empty for `smt`). -/
def litPrefix : StrKind → String
  | .smt => ""
  | .cp => "cp"
  | .u8 => "u8"
  | .u16 => "u16"
  | .u32 => "u32"

/-- The kind of a non-empty literal prefix. -/
def ofPrefix? (p : String) : Option StrKind :=
  if p.isEmpty then none else all.find? (·.litPrefix == p)

/-- The name of the kind in serialized forms such as Ion. -/
def name : StrKind → String
  | .smt => "smt"
  | k => k.litPrefix

def ofName? (n : String) : Option StrKind := all.find? (·.name == n)

instance : ToString StrKind := ⟨name⟩

/-- One more than the largest element of the carrier. -/
def bound : StrKind → Nat
  | .smt => 0x30000
  | .cp => 0x110000
  | .u8 => 0x100
  | .u16 => 0x10000
  | .u32 => 0x100000000

/-- The largest value `\x{…}` accepts syntactically: one unit of the carrier. -/
def maxUnit : StrKind → Nat
  | .u8 => 0xFF
  | .u16 => 0xFFFF
  | .u32 => 0xFFFFFFFF
  | .smt | .cp => 0x10FFFF

end StrKind

/-- The value of a string literal: a carrier and its elements. -/
structure UStrLit where
  kind : StrKind
  elems : Array Nat
  deriving DecidableEq, Inhabited, Repr, Hashable

namespace UStrLit

/-- Every element lies in the carrier. -/
def isValid (s : UStrLit) : Bool := s.elems.all (· < s.kind.bound)

def isSurrogate (n : Nat) : Bool := 0xD800 ≤ n && n ≤ 0xDFFF

/-- The UTF-8 bytes of a code point below `0x110000`. -/
def utf8Bytes (c : Nat) : Array Nat :=
  if c < 0x80 then #[c]
  else if c < 0x800 then #[0xC0 ||| (c >>> 6), 0x80 ||| (c &&& 0x3F)]
  else if c < 0x10000 then
    #[0xE0 ||| (c >>> 12), 0x80 ||| ((c >>> 6) &&& 0x3F), 0x80 ||| (c &&& 0x3F)]
  else
    #[0xF0 ||| (c >>> 18), 0x80 ||| ((c >>> 12) &&& 0x3F), 0x80 ||| ((c >>> 6) &&& 0x3F),
      0x80 ||| (c &&& 0x3F)]

/-- The UTF-16 units of a code point below `0x110000`; a surrogate is its own unit. -/
def utf16Units (c : Nat) : Array Nat :=
  if c < 0x10000 then #[c]
  else
    let d := c - 0x10000
    #[0xD800 + (d >>> 10), 0xDC00 + (d &&& 0x3FF)]

/--
The code point and length of the well-formed UTF-8 sequence starting at `i`, if there is one
(Unicode Table 3-7: no overlong forms, no surrogates, nothing above `0x10FFFF`).
-/
def utf8DecodeAt? (bs : Array Nat) (i : Nat) : Option (Nat × Nat) :=
  -- `0x100` is never a continuation byte, so reading past the end fails the range checks.
  let b (k : Nat) : Nat := bs.getD (i + k) 0x100
  let inR (x lo hi : Nat) : Bool := lo ≤ x && x ≤ hi
  let b0 := b 0
  if b0 < 0x80 then some (b0, 1)
  else if inR b0 0xC2 0xDF then
    if inR (b 1) 0x80 0xBF then some (((b0 &&& 0x1F) <<< 6) ||| (b 1 &&& 0x3F), 2) else none
  else if inR b0 0xE0 0xEF then
    let lo := if b0 == 0xE0 then 0xA0 else 0x80
    let hi := if b0 == 0xED then 0x9F else 0xBF
    if inR (b 1) lo hi && inR (b 2) 0x80 0xBF then
      some (((b0 &&& 0x0F) <<< 12) ||| ((b 1 &&& 0x3F) <<< 6) ||| (b 2 &&& 0x3F), 3)
    else none
  else if inR b0 0xF0 0xF4 then
    let lo := if b0 == 0xF0 then 0x90 else 0x80
    let hi := if b0 == 0xF4 then 0x8F else 0xBF
    if inR (b 1) lo hi && inR (b 2) 0x80 0xBF && inR (b 3) 0x80 0xBF then
      some (((b0 &&& 0x07) <<< 18) ||| ((b 1 &&& 0x3F) <<< 12) ||| ((b 2 &&& 0x3F) <<< 6)
        ||| (b 3 &&& 0x3F), 4)
    else none
  else none

/-! ## Decoding -/

private def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- `U+` and at least four uppercase hex digits, for messages. -/
private def uPlus (n : Nat) : String :=
  let h := (hex n).toUpper
  "U+" ++ String.ofList (List.replicate (4 - h.length) '0') ++ h

private def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- An error at a byte offset into the literal's text. -/
abbrev DecodeError := Nat × String

/--
Read the `{hex}` part of `\u{…}` or `\x{…}`, where `k` indexes the `{`. Returns the value and the
index after the `}`. `off` locates the escape for errors.
-/
private def readBraced (cs : Array Char) (k maxDigits : Nat) (what : String) (off : Nat) :
    Except DecodeError (Nat × Nat) := do
  let shape := what ++ " must be followed by '{', 1 to " ++ toString maxDigits ++
    " hex digits and '}'"
  unless cs.getD k ' ' == '{' do throw (off, shape)
  let mut v := 0
  let mut j := k + 1
  let mut n := 0
  for _ in [0:maxDigits + 1] do
    match hexVal? (cs.getD j ' ') with
    | some d =>
      if n == maxDigits then throw (off, shape)
      v := 16 * v + d
      j := j + 1
      n := n + 1
    | none => break
  unless n > 0 && cs.getD j ' ' == '}' do throw (off, shape)
  return (v, j + 1)

/-- Read exactly `digits` hex digits at `k`: the fixed-width forms `\xHH` and `\uHHHH` of Lean's
    string syntax. -/
private def readFixed (cs : Array Char) (k digits : Nat) (what : String) (off : Nat) :
    Except DecodeError (Nat × Nat) := do
  let mut v := 0
  for t in [0:digits] do
    match hexVal? (cs.getD (k + t) ' ') with
    | some d => v := 16 * v + d
    | none =>
      throw (off, what ++ " must be followed by '{', hex digits and '}', or by exactly " ++
        toString digits ++ " hex digits")
  return (v, k + digits)

/-- Read a `\u` or `\x` escape's value at `k`: the braced form when `{` follows, else Lean's
    fixed-width form of `fixedDigits` digits. -/
private def readEscape (cs : Array Char) (k maxDigits fixedDigits : Nat) (what : String)
    (off : Nat) : Except DecodeError (Nat × Nat) :=
  if cs.getD k ' ' == '{' then readBraced cs k maxDigits what off
  else readFixed cs k fixedDigits what off

/-- The elements a code point (a raw character or `\u{c}`) contributes in carrier `kind`. -/
private def codePointElems (kind : StrKind) (c : Nat) : Except String (Array Nat) :=
  match kind with
  | .smt =>
    if c < 0x30000 then .ok #[c]
    else .error (uPlus c ++ " is outside the SMT-LIB string alphabet, which stops below 0x30000")
  | .cp | .u32 => .ok #[c]
  | .u16 => .ok (utf16Units c)
  | .u8 =>
    if isSurrogate c then .error (uPlus c ++ " is a surrogate, which has no UTF-8 encoding")
    else .ok (utf8Bytes c)

/-- The index of the first character at or after `i` that is not a space, a tab or a line
break. -/
private def skipWhite (cs : Array Char) (i : Nat) : Nat :=
  if h : i < cs.size then
    if cs[i] == ' ' || cs[i] == '\t' || cs[i] == '\n' || cs[i] == '\r' then skipWhite cs (i + 1)
    else i
  else i
termination_by cs.size - i

/--
Decode the body of a literal: `i` indexes the character after the opening quote, `off` is its
byte offset. `fuel` bounds the number of pieces.
-/
private def decodeBody (kind : StrKind) (cs : Array Char) :
    Nat → Nat → Array Nat → Nat → Except DecodeError UStrLit
  | _, off, _, 0 => throw (off, "unterminated string literal")
  | i, off, acc, fuel + 1 =>
    if h : i < cs.size then
      let c := cs[i]
      if c == '"' then
        if i + 1 == cs.size then pure ⟨kind, acc⟩
        else throw (off + 1, "unexpected text after the closing quote of a string literal")
      else if c == '\\' then
        let single (v : Nat) := decodeBody kind cs (i + 2) (off + 2) (acc.push v) fuel
        if i + 1 ≥ cs.size then throw (0, "unterminated string literal") else
        -- A gap, as in Lean: `\` and a line break, then the white space that follows, stand for
        -- nothing.
        let next := cs.getD (i + 1) ' '
        if next == '\n' || (next == '\r' && cs.getD (i + 2) ' ' == '\n') then
          let j := skipWhite cs (i + (if next == '\n' then 2 else 3))
          decodeBody kind cs j (off + (j - i)) acc fuel else
        match next with
        | '\\' => single 0x5C
        | '"' => single 0x22
        | 'n' => single 0x0A
        | 'r' => single 0x0D
        | 't' => single 0x09
        | '0' => single 0x00
        | '\'' => single 0x27
        | 'u' => do
          let (v, j) ← readEscape cs (i + 2) 6 4 "\\u" off
          if v > 0x10FFFF then
            throw (off, "\\u{" ++ hex v ++ "} is above the largest code point U+10FFFF")
          match codePointElems kind v with
          | .ok es => decodeBody kind cs j (off + (j - i)) (acc ++ es) fuel
          | .error msg => throw (off, msg)
        | 'x' => do
          let (v, j) ← readEscape cs (i + 2) 8 2 "\\x" off
          if kind == .smt && v ≥ kind.bound then
            throw (off, "\\x{" ++ hex v ++
              "} is outside the SMT-LIB string alphabet, which stops below 0x30000")
          if v > kind.maxUnit then
            throw (off, "\\x{" ++ hex v ++ "} does not fit in one unit of a " ++
              kind.litPrefix ++ " literal, whose largest unit is 0x" ++ hex kind.maxUnit)
          decodeBody kind cs j (off + (j - i)) (acc.push v) fuel
        | e =>
          throw (off, "unknown escape sequence '\\" ++ e.toString ++ "' in a string literal")
      else
        match codePointElems kind c.toNat with
        | .ok es => decodeBody kind cs (i + 1) (off + c.utf8Size) (acc ++ es) fuel
        | .error msg => throw (off, msg)
    else throw (0, "unterminated string literal")

/--
Decode the text of a string literal, prefix and quotes included. On failure, returns the byte
offset into `raw` of the offending piece (`0` for an unterminated literal) and a message.
-/
def decode (raw : String) : Except DecodeError UStrLit := do
  let cs := raw.toList.toArray
  let some q := cs.findIdx? (· == '"')
    | throw (0, "expected a string literal")
  let pfx := String.ofList (cs.extract 0 q).toList
  let kind ← if pfx.isEmpty then pure StrKind.smt else
    match StrKind.ofPrefix? pfx with
    | some k => pure k
    | none => throw (0, "unknown string literal prefix '" ++ pfx ++ "'")
  decodeBody kind cs (q + 1) (q + 1) #[] cs.size

/-! ## Printing -/

/--
A conservative test for a code point that may print as itself inside a literal. It rejects:

* the C0 and C1 controls, DEL, the no-break space and the soft hyphen;
* surrogates, private-use code points, noncharacters, and everything from `0x30000` up (which
  covers the tag characters `U+E0000`-`U+E007F`);
* invisible format and space characters: `U+034F`, `U+061C`, `U+115F`-`U+1160`, `U+1680`,
  `U+17B4`-`U+17B5`, `U+180B`-`U+180F`, `U+2000`-`U+200F` (spaces, zero-width characters and
  directional marks), `U+2028`-`U+202F` (separators and bidi embeddings and overrides),
  `U+205F`-`U+206F` (bidi isolates and invisible operators), `U+3000`, `U+3164`,
  `U+FE00`-`U+FE0F` (variation selectors), `U+FEFF`, `U+FFA0`, `U+FFF0`-`U+FFFB`;
* a combining mark from a common combining range (`isCombiningMark`) unless `afterText`, that is,
  unless the previous element printed as a character it can attach to.

Everything else prints as itself; the test does not consult Unicode's tables of assigned
characters.
-/
def isPrintable (c : Nat) (afterText : Bool := true) : Bool :=
  let inR (lo hi : Nat) : Bool := lo ≤ c && c ≤ hi
  if c < 0x20 then false
  else if c < 0x7F then true
  else if c ≤ 0xA0 || c == 0xAD then false
  else if isSurrogate c || c ≥ 0x30000 then false
  else if inR 0xE000 0xF8FF || inR 0xFDD0 0xFDEF || c % 0x10000 ≥ 0xFFFE then false
  else if c == 0x34F || c == 0x61C || inR 0x115F 0x1160 || c == 0x1680 || inR 0x17B4 0x17B5
      || inR 0x180B 0x180F || inR 0x2000 0x200F || inR 0x2028 0x202F || inR 0x205F 0x206F
      || c == 0x3000 || c == 0x3164 || inR 0xFE00 0xFE0F || c == 0xFEFF || c == 0xFFA0
      || inR 0xFFF0 0xFFFB then false
  else if isCombiningMark c then afterText
  else true
where
  /-- Combining marks of the generic combining blocks and of the scripts whose marks most often
      occur in identifiers and messages. An approximation of the `Mn`/`Me` categories. -/
  isCombiningMark (c : Nat) : Bool :=
    let inR (lo hi : Nat) : Bool := lo ≤ c && c ≤ hi
    inR 0x300 0x36F || inR 0x483 0x489 || inR 0x591 0x5BD || c == 0x5BF || inR 0x5C1 0x5C2
      || inR 0x5C4 0x5C5 || c == 0x5C7 || inR 0x610 0x61A || inR 0x64B 0x65F || c == 0x670
      || inR 0x6D6 0x6DC || inR 0x6DF 0x6E4 || inR 0x6E7 0x6E8 || inR 0x6EA 0x6ED
      || inR 0x900 0x903 || inR 0x93A 0x94F || inR 0x951 0x957 || inR 0x962 0x963
      || inR 0xE31 0xE31 || inR 0xE34 0xE3A || inR 0xE47 0xE4E || inR 0x1AB0 0x1AFF
      || inR 0x1DC0 0x1DFF || inR 0x20D0 0x20FF || inR 0x302A 0x302F || inR 0x3099 0x309A
      || inR 0xFE20 0xFE2F

/-- How one element (or, for `u16`/`u8`, one decoded sequence) prints. -/
private inductive Piece where
  /-- A code point: itself when printable, `\u{…}` otherwise. -/
  | cp (c : Nat)
  /-- Always `\u{…}`. -/
  | u (c : Nat)
  /-- Always `\x{…}`. -/
  | x (h : Nat)

private def pieces (s : UStrLit) : Array Piece :=
  let es := s.elems
  match s.kind with
  | .smt | .cp => es.map fun e =>
    if isSurrogate e then .u e else if e < 0x110000 then .cp e else .x e
  | .u32 => es.map fun e => if isSurrogate e || e ≥ 0x110000 then .x e else .cp e
  | .u16 => Id.run do
    let mut out := #[]
    let mut i := 0
    for _ in [0:es.size] do
      if i < es.size then
        let e := es[i]!
        let e' := es.getD (i + 1) 0
        if 0xD800 ≤ e && e ≤ 0xDBFF && 0xDC00 ≤ e' && e' ≤ 0xDFFF && i + 1 < es.size then
          out := out.push (.cp (0x10000 + ((e - 0xD800) <<< 10) + (e' - 0xDC00)))
          i := i + 2
        else
          out := out.push (if isSurrogate e then .u e else if e < 0x10000 then .cp e else .x e)
          i := i + 1
    return out
  | .u8 => Id.run do
    let mut out := #[]
    let mut i := 0
    for _ in [0:es.size] do
      if i < es.size then
        match utf8DecodeAt? es i with
        | some (c, n) =>
          out := out.push (.cp c)
          i := i + n
        | none =>
          out := out.push (.x es[i]!)
          i := i + 1
    return out

private def namedEscape? : Nat → Option String
  | 0x5C => some "\\\\"
  | 0x22 => some "\\\""
  | 0x0A => some "\\n"
  | 0x0D => some "\\r"
  | 0x09 => some "\\t"
  | 0x00 => some "\\0"
  | _ => none

/-- Piece `i` is a `#` followed by the code points `end`. -/
private def startsEnd (ps : Array Piece) (i : Nat) : Bool :=
  let isCp (k : Nat) (c : Char) : Bool :=
    match ps[k]? with
    | some (.cp n) => n == c.toNat
    | _ => false
  isCp i '#' && isCp (i + 1) 'e' && isCp (i + 2) 'n' && isCp (i + 3) 'd'

private def render (s : UStrLit) (ascii : Bool) : String := Id.run do
  let ps := pieces s
  let mut out := s.kind.litPrefix ++ "\""
  -- Whether the previous piece printed as a character a combining mark can attach to.
  let mut afterText := false
  for h : i in [0:ps.size] do
    match ps[i] with
    | .x h =>
      out := out ++ "\\x{" ++ hex h ++ "}"
      afterText := false
    | .u c =>
      out := out ++ "\\u{" ++ hex c ++ "}"
      afterText := false
    | .cp c =>
      match namedEscape? c with
      | some e =>
        out := out ++ e
        afterText := false
      | none =>
        if (c == 0x23 && startsEnd ps i) || !isPrintable c afterText || (ascii && c ≥ 0x7F) then
          out := out ++ "\\u{" ++ hex c ++ "}"
          afterText := false
        else
          out := out.push (Char.ofNat c)
          afterText := true
  return out.push '"'

/-- The canonical spelling of a literal. -/
def format (s : UStrLit) : String := render s (ascii := false)

/-- The canonical spelling of a literal using ASCII characters only. -/
def formatAscii (s : UStrLit) : String := render s (ascii := true)

instance : ToString UStrLit := ⟨format⟩

end UStrLit

end StrataDDM
end
