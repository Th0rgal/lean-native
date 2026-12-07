import Std.Data.HashMap
import Std.Data.HashSet

/-!
# `twins` & Comment-Hygiene Gate (`LeanNative.Lint.Twins`)

Modelled after `tacitresearch/lanes` (`LanesCli/Twins.lean` & `LanesCli/Lint.lean`):
1. Splits Lean source text into `(codeOnly, commentsOnly)` preserving exact line numbers.
2. Rejects twin declarations in the same namespace (`X` beside `X ++ suffix` or `prefix ++ X`
   for replacement affixes such as `Typed`, `Safe`, `New`, `Old`, `M`, `'`, `Effect`, `Raw`):
   a replacement lands with its predecessor's deletion.
3. Rejects comments claiming replaced code is still retained alongside its replacement.
-/

namespace LeanNative.Lint.Twins

/-- Count consecutive `#` characters starting at `start` in `chars`. -/
private def countHashes (chars : Array Char) (start : Nat) : Nat := Id.run do
  let mut k := 0
  while start + k < chars.size && chars[start + k]! == '#' do
    k := k + 1
  return k

/-- Split `src` into `(codeWithoutCommentsOrStringLiterals, commentsOnly)`, keeping `\n` line alignment.
    Handles nested `/- ... -/` block comments, `--` line comments, raw string literals `r#"..."#`
    (so embedded quotes never desynchronize `inStr`), and interpolated string expressions
    `s!"...{expr}..."` / `m!"...{expr}..."` / `f!"...{expr}..."` (keeping `{expr}` in `code` so
    `no-sorry`, `no-forbidden-tcb`, and `trusted-listed` scan inside interpolated expressions). -/
def splitCommentsAndStrings (src : String) : String × String := Id.run do
  let chars := src.toList.toArray
  let mut code : Array Char := #[]
  let mut notes : Array Char := #[]
  let mut depth : Nat := 0
  let mut inLine : Bool := false
  let mut inStr : Bool := false
  let mut inInterpStr : Bool := false
  let mut interpBraceStack : List Nat := []
  let mut rawHashes? : Option Nat := none
  let mut skip : Nat := 0
  for h : i in [0:chars.size] do
    let c := chars[i]
    let next := chars[i + 1]?
    let blank := if c == '\n' then '\n' else ' '
    let mut isCode := false
    let mut isNote := false
    if skip > 0 then
      skip := skip - 1
    else if inLine then
      if c == '\n' then inLine := false
      isNote := true
    else if depth > 0 then
      if c == '/' && next == some '-' then
        depth := depth + 1
        skip := 1
      else if c == '-' && next == some '/' then
        depth := depth - 1
        skip := 1
      else
        isNote := true
    else if let some hCnt := rawHashes? then
      if c == '"' && countHashes chars (i + 1) >= hCnt then
        rawHashes? := none
        skip := hCnt
        isCode := true
    else if inStr then
      if c == '\\' then
        skip := 1
      else if inInterpStr && c == '{' then
        inStr := false
        inInterpStr := false
        interpBraceStack := 1 :: interpBraceStack
        isCode := true
      else if c == '"' then
        inStr := false
        inInterpStr := false
        isCode := true
    else if c == '-' && next == some '-' then
      inLine := true
      skip := 1
    else if c == '/' && next == some '-' then
      depth := 1
      skip := 1
    else if c == 'r' && (let hCnt := countHashes chars (i + 1); chars[i + 1 + hCnt]? == some '"') then
      let hCnt := countHashes chars (i + 1)
      rawHashes? := some hCnt
      skip := hCnt + 1
      isCode := true
    else if (c == 's' || c == 'm' || c == 'f') && next == some '!' && chars[i + 2]? == some '"' then
      inStr := true
      inInterpStr := true
      skip := 2
      isCode := true
    else if c == '"' then
      inStr := true
      inInterpStr := false
      isCode := true
    else if c == '{' && !interpBraceStack.isEmpty then
      match interpBraceStack with
      | top :: rest => interpBraceStack := (top + 1) :: rest
      | [] => pure ()
      isCode := true
    else if c == '}' && !interpBraceStack.isEmpty then
      match interpBraceStack with
      | 1 :: rest =>
        interpBraceStack := rest
        inStr := true
        inInterpStr := true
      | (top + 1) :: rest =>
        interpBraceStack := top :: rest
      | _ => pure ()
      isCode := true
    else if c == '\'' && next == some '\\' && chars[i + 3]? == some '\'' then
      skip := 3
      isCode := true
    else if c == '\'' && chars[i + 2]? == some '\'' then
      skip := 2
      isCode := true
    else
      isCode := true
    code := code.push (if isCode then c else blank)
    notes := notes.push (if isNote then c else blank)
  return (String.ofList code.toList, String.ofList notes.toList)

def modifiers : List String :=
  ["private", "protected", "noncomputable", "partial", "unsafe", "public", "local", "scoped", "meta"]

/-- Strip leading whitespace, `@[...]` attribute blocks, and declaration modifiers. -/
def stripAttrsAndMods (line : String) : List String := Id.run do
  let cs := line.toList.toArray
  let mut i := 0
  while i < cs.size do
    while i < cs.size && cs[i]!.isWhitespace do i := i + 1
    if i + 1 < cs.size && cs[i]! == '@' && cs[i + 1]! == '[' then
      i := i + 2
      let mut d := 1
      while i < cs.size && d > 0 do
        if cs[i]! == '[' then d := d + 1
        else if cs[i]! == ']' then d := d - 1
        i := i + 1
    else
      let start := i
      while i < cs.size && !cs[i]!.isWhitespace do i := i + 1
      let word := String.ofList (cs.extract start i).toList
      if !modifiers.contains word then
        i := start
        break
  let rest := String.ofList (cs.extract i cs.size).toList
  return (rest.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")

def suffixes : List String :=
  ["E", "ME", "Typed", "Safe", "With", "2", "New", "Old", "Legacy"]

def functionSuffixes : List String := ["M", "'"]

def prefixes : List String :=
  ["Effect", "Typed", "Raw", "effect", "typed"]

def declares : List String :=
  ["def", "abbrev", "structure", "inductive", "class", "opaque"]

def nameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '.' || c == '?' || c == '!' || c.toNat > 127

def declared (word : String) : Option String :=
  let name := String.ofList (word.toList.takeWhile nameChar)
  let name := (name.splitOn ".{").headD ""
  let name := (name.dropEndWhile (· == '.')).toString
  if name.isEmpty || !(name.front.isAlpha || name.front == '_' || name.front.toNat > 127) then none
  else some name

/-- Extract `(fullyQualifiedDeclName, lineFrom1)` from comment-stripped Lean code. -/
def declarations (code : String) : List (String × Nat) := Id.run do
  let mut openNs : List (Option String) := []
  let mut found : Array (String × Nat) := #[]
  for (line, k) in (code.splitOn "\n").zipIdx do
    let words := stripAttrsAndMods line
    let words := match words with
      | "class" :: "inductive" :: rest => "inductive" :: rest
      | "class" :: "abbrev" :: rest => "abbrev" :: rest
      | other => other
    match words with
    | "namespace" :: name :: _ => openNs := some name :: openNs
    | "section" :: _ | ["mutual"] => openNs := none :: openNs
    | "end" :: _ => openNs := openNs.drop 1
    | keyword :: word :: _ =>
      if declares.contains keyword then
        if let some name := declared word then
          let full :=
            if name.startsWith "_root_." then (name.drop 7).toString
            else ".".intercalate (openNs.reverse.filterMap id ++ [name])
          found := found.push (full, k + 1)
    | _ => pure ()
  return found.toList

def splitLast (full : String) : String × String :=
  match (full.splitOn ".").reverse with
  | last :: before => (".".intercalate before.reverse, last)
  | [] => ("", full)

def joinNs (ns last : String) : String :=
  if ns.isEmpty then last else ns ++ "." ++ last

def capitalized (s : String) : String :=
  match s.toList with
  | c :: rest => String.ofList (c.toUpper :: rest)
  | [] => s

def twinsOf (full : String) : List String :=
  let (ns, last) := splitLast full
  let isFn := !last.isEmpty && last.front.isLower
  ((suffixes ++ if isFn then functionSuffixes else []).map fun s => joinNs ns (last ++ s)) ++
    prefixes.flatMap fun p => [joinNs ns (p ++ capitalized last), joinNs ns (p ++ last)]

/-- Find all `(orig, twin, file, line)` twin pairs across `(declName, file, line)` entries. -/
def findTwinPairs (decls : List (String × String × Nat)) : List (String × String × String × Nat) := Id.run do
  let mut places : Std.HashMap String (String × Nat) := {}
  for (name, file, line) in decls do
    unless places.contains name do
      places := places.insert name (file, line)
  let mut found : Array (String × String × String × Nat) := #[]
  let mut seen : Std.HashSet (String × String) := {}
  for (name, _, _) in decls do
    for twin in (twinsOf name).eraseDups do
      if twin != name && !seen.contains (name, twin) then
        if let some (file, line) := places[twin]? then
          seen := seen.insert (name, twin)
          found := found.push (name, twin, file, line)
  return found.toList

def keptWords : List String := ["legacy", "deprecated", "kept for"]

/-- Lines (1-indexed) in `comments` containing any of `keptWords`. -/
def findKeptCommentLines (comments : String) : List Nat :=
  (comments.splitOn "\n").zipIdx.filterMap fun (line, k) =>
    let lower := line.toLower
    if keptWords.any fun w => (lower.splitOn w).length > 1 then some (k + 1) else none

end LeanNative.Lint.Twins
