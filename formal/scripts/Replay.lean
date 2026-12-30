import Lean
import Lean.Replay
/-!
# Check transitive axioms and replay the project

Run `lake env lean -j1 --run scripts/Replay.lean roots.txt`.
For a shared traversal use `-- --grouped roots.txt` in place of `roots.txt`.
The first `--` ends Lean's option parsing.

The project roots come from the Lean library targets in lakefile.toml.
Inventory membership uses the owning source module. A theorem can live
in a different namespace. Use the complete theorem name in roots.txt.
-/
open Lean

private def projectRoots : Array Name := #[`Mapping]
private def packages : List String := ["mathlib", "plausible", "LeanSearchClient", "importGraph", "proofwidgets", "aesop", "Qq", "batteries", "Cli"]
private def hasMathlib : Bool := packages.contains "mathlib"
private abbrev Names := Std.HashSet Name

private def localModule (m : Name) : Bool :=
  projectRoots.any (·.isPrefixOf m)

private def spelling (n : Name) : String := n.toString false

private def ordered (names : Names) : Array Name :=
  names.toArray.qsort fun a b => spelling a < spelling b

private def owner (env : Environment) (n : Name) : IO Name := do
  let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"No owner for {n}"
  return env.header.moduleNames[idx.toNat]!

private def sourceModules : IO Names := do
  let mut found : Names := {}
  for root in projectRoots do
    let folder := System.FilePath.mk (spelling root)
    let umbrella := folder.addExtension "lean"
    unless ← umbrella.pathExists do
      throw <| IO.userError s!"Missing {umbrella}. Run from the project root."
    found := found.insert root
    if ← folder.isDir then
      for p in ← folder.walkDir do
        if p.extension != some "lean" then continue
        let m := (p.withExtension "").components.foldl Name.str .anonymous
        if found.contains m || (spelling m).toName != m then
          throw <| IO.userError s!"Ambiguous source module {p}"
        found := found.insert m
  return found

private def compiledPath (m : Name) : IO System.FilePath := do
  IO.FS.realPath (← findOLean m)

private def checkPath (m : Name) (dir : System.FilePath) : IO Unit := do
  let actual ← compiledPath m
  unless actual == modToFilePath (← IO.FS.realPath dir) m "olean" do
    throw <| IO.userError s!"Unexpected compiled module for {m} at {actual}"

/-- Library modules must resolve within the toolchain or pinned dependencies,
including transitive imports. The package cache may live behind a symlink. -/
private def libraryDirs (stdlib : System.FilePath) : IO (Array System.FilePath) := do
  let mut dirs := #[← IO.FS.realPath stdlib]
  for pkg in packages do
    let dir := System.FilePath.mk ".lake/packages" / pkg / ".lake/build/lib/lean"
    if ← dir.isDir then dirs := dirs.push (← IO.FS.realPath dir)
  return dirs

/-- Even a discarded `example` should avoid proof shortcuts. This lexical
check complements the declaration and axiom checks. Use Lean's lexer to
skip strings, line comments and nested comments, treating doc comments
as ordinary block comments. -/
private def checkSource (file : System.FilePath) (src : String) : IO Unit := do
  let markers := ["sorry", "admit", "native", "ofReduce", "unsafe", "partial"]
  unless markers.any (fun s => (src.splitOn s).length > 1) do return
  let forbidden := ["sorry", "sorryAx", "admit", "unsafe", "partial", "native_decide",
    "Lean.ofReduceBool", "Lean.ofReduceNat", "ofReduceBool", "ofReduceNat"]
  let text := (src.replace "/--" "/- -").replace "/-!" "/- !"
  let input := Parser.mkInputContext text file.toString
  let env ← mkEmptyEnvironment
  let ctx : Parser.ParserModuleContext := {env, options := {}}
  let tokens := Parser.getTokenTable env
  let cache := Parser.initCacheForInput input.input
  let mut pos : String.Pos := 0
  let mut previous := ""
  while !input.input.atEnd pos do
    let s := Parser.whitespace.run input ctx tokens {cache, pos}
    if input.input.atEnd s.pos then break
    let t := (Parser.tokenFn []).run input ctx tokens {cache, pos := s.pos}
    if t.hasError || t.stxStack.isEmpty || t.pos ≤ s.pos then
      -- Symbols introduced by imports need not be in the empty token table.
      previous := String.singleton (input.input.get s.pos)
      pos := input.input.next s.pos
      continue
    pos := t.pos
    let word := match t.stxStack.back with
      | .ident _ _ n _ => spelling n
      | .atom _ a => a
      | _ => ""
    if forbidden.contains word || word == "native" && previous == "+" then
      let line := (input.fileMap.toPosition s.pos).line
      throw <| IO.userError s!"Disallowed proof token {word} in {file} on line {line}"
    previous := word

/-- Derive the replay base only from direct library imports of project
modules. Check the compiled headers against Lean's source header parser. -/
private def checkModules (env : Environment) : IO (Array Import × Std.HashMap Name Nat) := do
  let sources ← sourceModules
  let stdlib ← getLibDir (← findSysroot)
  let dirs ← libraryDirs stdlib
  let mut base : Names := {}
  let mut sizes : Std.HashMap Name Nat := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless localModule m do
      let actual ← compiledPath m
      unless dirs.any (fun dir => actual == modToFilePath dir m "olean") do
        throw <| IO.userError s!"Foreign module outside the library paths {m} at {actual}"
      continue
    unless sources.contains m do throw <| IO.userError s!"Imported module without source {m}"
    checkPath m ".lake/build/lib/lean"
    let path := modToFilePath "." m "lean"
    let src ← IO.FS.readFile path
    checkSource path src
    let (parsed, _, messages) ← Elab.parseImports src (some path.toString)
    if messages.hasErrors || parsed.map toString != data.imports.map toString then
      throw <| IO.userError s!"Source and compiled imports disagree in {path}"
    sizes := sizes.insert m (src.splitOn "\n").length
    for imp in data.imports do
      let dep := imp.module
      if imp.runtimeOnly then throw <| IO.userError s!"Runtime-only import {dep} in {m}"
      if localModule dep || base.contains dep then continue
      if [`Init, `Std, `Lean].contains dep.getRoot then
        checkPath dep stdlib
      else if hasMathlib && dep.getRoot == `Mathlib then
        checkPath dep ".lake/packages/mathlib/.lake/build/lib/lean"
      else
        throw <| IO.userError s!"Unrecognized dependency {dep} in {m}"
      base := base.insert dep
  for m in ordered sources do
    unless sizes.contains m do throw <| IO.userError s!"Source module was never imported {m}"
  return ((ordered base).map (fun m => { module := m }), sizes)

/-- A source range takes priority even for names that resemble equation lemmas. -/
private def generated (env : Environment) (n : Name) : Bool := Id.run do
  if n.isInternalDetail then return true
  let .str parent suffix := n | return false
  let some info := env.find? parent | return false
  return (info.isCtor && ["inj", "injEq", "sizeOf_spec"].contains suffix) ||
    (info.isInductive && suffix == "brecOn") ||
    -- DecEq.lean's mkEnumOfNatThm creates a safe inverse theorem.
    -- It has no source range. It remains included in the kernel replay.
    (info.isInductive && suffix == "ofNat_toCtorIdx" &&
      env.contains (.str parent "ofNat") && env.contains (.str parent "toCtorIdx")) ||
    (info.isDefinition && suffix == "eq_def")

/-- Lean can generate the same equation lemma on demand in different
modules. Each additional copy is checked separately in Replay.lean. -/
private def equationLemma (env : Environment) (n : Name) : Bool := Id.run do
  let .str parent suffix := n | return false
  let some info := env.find? parent | return false
  return info.isDefinition && (suffix == "eq_def" ||
    suffix.startsWith "eq_" && suffix.length > 3 && (suffix.drop 3).toList.all Char.isDigit)

/-- Compare universe names, exact types and available proof or value terms. -/
private def exactDeclaration (a b : ConstantInfo) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && Expr.equal a.type b.type &&
    match a.value? true, b.value? true with
    | some x, some y => Expr.equal x y
    | none, none => true
    | _, _ => false

/-- Code generation introduces implementation declarations, including
unsafe axiom placeholders for specialized code. An unfamiliar suffix,
source range or reference from a safe declaration is an error. -/
private def compilerHelper (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .str parent suffix := ci.name | return false
  let numbered (p : String) :=
    suffix.startsWith p && suffix.length > p.length && (suffix.drop p.length).toList.all Char.isDigit
  if ci.isPartial then
    -- Total recursive definitions also get this helper. A partial
    -- definition would leave an opaque constant at its parent name.
    let some (.defnInfo info) := env.find? parent | return false
    return suffix == "_unsafe_rec" && info.safety == .safe
  if !ci.isUnsafe then return false
  if numbered "_spec_" || numbered "_elambda_" then return true
  return !ci.isAxiom && ["_cstage1", "_cstage2"].contains suffix

private structure Inventory where
  base : Array Import
  sizes : Std.HashMap Name Nat
  publicNames : Names
  safe : Names
  compiler : Names
  aliases : Array (Name × TheoremVal)
  placeholders : Nat

private def inventory (env : Environment) : IO Inventory := do
  let (base, sizes) ← checkModules env
  let mut publicNames : Names := {}
  let mut safe : Names := {}
  let mut compiler : Names := {}
  let mut aliases := #[]
  let mut placeholders := 0
  for md in env.header.moduleNames, data in env.header.moduleData do
    unless localModule md do continue
    for ci in data.constants do
      let n := ci.name
      let ranged := declRangeExt.contains env n
      if (← owner env n) != md then
        let conflict := IO.userError s!"Conflicting declaration owner {md} {n}"
        let some (.thmInfo prior) := env.find? n | throw conflict
        let .thmInfo copy := ci | throw conflict
        unless safe.contains n && !ranged && !isPrivateName n && equationLemma env n &&
            prior.levelParams == copy.levelParams && Expr.eqv prior.type copy.type &&
            !ci.getUsedConstantsAsSet.contains n do
          throw conflict
        aliases := aliases.push (md, copy)
        continue
      if safe.contains n || compiler.contains n then
        throw <| IO.userError s!"Repeated declaration {md} {n}"
      -- Only internal, unranged compiler helpers may be outside replay.
      if ci.isUnsafe || ci.isPartial then
        if ranged || !compilerHelper env ci then
          throw <| IO.userError s!"Unsafe or partial declaration {md} {n}"
        if ci.isAxiom then placeholders := placeholders+1
        compiler := compiler.insert n
        continue
      if ci.isAxiom then throw <| IO.userError s!"Project axiom {md} {n}"
      safe := safe.insert n
      unless ci.isTheorem && !isPrivateName n && !env.isProjectionFn n do continue
      unless ranged do
        if generated env n then continue
        throw <| IO.userError s!"Unclassified theorem without source range {md} {n}"
      let s := spelling n
      if s.toName != n || s.isEmpty || s.toList.any Char.isWhitespace then
        throw <| IO.userError s!"Cannot represent theorem in the inventory {n}"
      let some loc := declRangeExt.find? env n | throw <| IO.userError s!"No location for {n}"
      unless 0 < loc.range.pos.line && loc.range.pos.line ≤ loc.selectionRange.pos.line &&
          loc.selectionRange.pos.line ≤ loc.range.endPos.line &&
          loc.range.endPos.line ≤ sizes[md]! do
        throw <| IO.userError s!"Out-of-range declaration {md} {n}"
      publicNames := publicNames.insert n
  if publicNames.isEmpty then throw <| IO.userError "No public project theorems."
  return {base, sizes, publicNames, safe, compiler, aliases, placeholders}

private def checkedList (path : System.FilePath) (inv : Inventory) : IO (Array Name) := do
  let mut seen : Names := {}
  let mut names := #[]
  for line in ← IO.FS.lines path do
    let s := line.trim
    if s.isEmpty then continue
    let n := s.toName
    if spelling n != s || !inv.publicNames.contains n then
      throw <| IO.userError s!"Expected a public project theorem, got {s}"
    if seen.contains n then throw <| IO.userError s!"Duplicate theorem {s}"
    seen := seen.insert n
    names := names.push n
  let mut missing := 0
  for n in ordered inv.publicNames do
    unless seen.contains n do
      IO.eprintln s!"missing\t{spelling n}"
      missing := missing+1
  if missing > 0 then throw <| IO.userError s!"Missing {missing} public theorems."
  return names

private def projectEnv : IO Environment := do
  unless versionString == "4.19.0" do throw <| IO.userError "Use the Lean 4.19.0 toolchain."
  initSearchPath (← findSysroot)
  importModules (projectRoots.map fun m => {module := m}) {}

private def axiomList (st : CollectAxioms.State) : String :=
  String.intercalate "," ((st.axioms.map spelling).qsort (· < ·)).toList

private def allowed (st : CollectAxioms.State) (scope : String) : IO Unit := do
  for ax in st.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected transitive axiom {ax} in {scope}"

/-- Include private proofs and unused definitions by starting from every
safe constant. The visited set memoizes common dependencies. -/
private def checkAxioms (env : Environment) (inv : Inventory)
    (initial : CollectAxioms.State := {}) : IO Unit := do
  let mut roots := inv.safe
  -- Lookup by name alone would miss a proof term from a second module.
  for (_, copy) in inv.aliases do
    for c in (ConstantInfo.thmInfo copy).getUsedConstantsAsSet do
      roots := roots.insert c
  let (_, st) := ((roots.forM CollectAxioms.collect).run env).run initial
  allowed st "the full project"
  for n in inv.compiler do
    if st.visited.contains n then
      throw <| IO.userError s!"Unsafe or partial helper reached by a safe declaration {n}"
  IO.println s!"axioms\t{axiomList st}\tsafe\t{inv.safe.size}\tcompiler\t{inv.compiler.size}\taliases\t{inv.aliases.size}\tplaceholders\t{inv.placeholders}"

private def inspectRoots (env : Environment) (inv : Inventory) (names : Array Name)
    (grouped : Bool) : IO Unit := do
  let mut shared : CollectAxioms.State := {}
  for n in names do
    let md ← owner env n
    let (_, st) := ((CollectAxioms.collect n).run env).run shared
    allowed st (spelling n)
    if grouped then
      IO.println s!"grouped-root\t{spelling n}\t{md}"
      shared := st
    else
      let mut modules : Names := {}
      for c in st.visited do
        if let some idx := env.getModuleIdxFor? c then
          let m := env.header.moduleNames[idx.toNat]!
          if localModule m then modules := modules.insert m
      let deps := String.intercalate "," ((ordered modules).toList.map spelling)
      IO.println s!"root\t{spelling n}\t{md}\t{axiomList st}\t{deps}"
  if grouped then IO.println s!"grouped-axioms\t{axiomList shared}"
  checkAxioms env inv shared

/-- Distinct imports can supply alpha-equivalent equations with different
proofs. Check each extra proof at its own exact type, under a temporary fresh
name to avoid colliding with the canonical theorem. Keep no added constant. -/
private def replayCopy (checked : Environment) (copy : TheoremVal) : IO Unit := do
  let name := Name.str .anonymous "_auditTemporaryEquation"
  if (checked.toKernelEnv.find? name).isSome then
    throw <| IO.userError "Temporary declaration name already in use."
  let tmp := ConstantInfo.thmInfo {copy with name, all := [name]}
  let group := ({} : Std.HashMap Name ConstantInfo).insert name tmp
  let result ← checked.replay group
  let some actual := result.toKernelEnv.find? name |
    throw <| IO.userError s!"Missing replayed equation {copy.name}"
  unless exactDeclaration tmp actual do
    throw <| IO.userError s!"Replayed equation differs from the original {copy.name}"

/-- The base contains only direct library imports and their dependencies.
Replay every safe project declaration, including private calculations that
have no public callers. Keep the rechecked kernel state between modules. -/
private def replayProject (env : Environment) (inv : Inventory) : IO Nat := do
  IO.eprintln s!"Library imports {inv.base.map toString}"
  let base ← importModules inv.base {}
  let mut trusted : Names := {}
  for md in base.header.moduleNames do
    if localModule md then throw <| IO.userError s!"Project module in library base {md}"
    trusted := trusted.insert md
  for md in env.header.moduleNames do
    unless localModule md || trusted.contains md do
      throw <| IO.userError s!"Unaccounted module {md}"
  let mut checked := base
  let mut count := 0
  let mut copies := 0
  for md in env.header.moduleNames, data in env.header.moduleData do
    unless localModule md do continue
    let mut group : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if inv.compiler.contains ci.name || (← owner env ci.name) != md then continue
      if !inv.safe.contains ci.name || (checked.toKernelEnv.find? ci.name).isSome then
        throw <| IO.userError s!"Cannot replay {md} {ci.name}"
      group := group.insert ci.name ci
    if !group.isEmpty then
      IO.eprintln s!"Verifying {md} ({group.size})"
      let fresh ← checked.replay group
      checked := Environment.ofKernelEnv fresh.toKernelEnv
      count := count + group.size
    for (source, copy) in inv.aliases do
      if source == md then
        IO.eprintln s!"Verifying an additional proof of {copy.name} from {md}"
        replayCopy checked copy
        copies := copies + 1
  if count != inv.safe.size || copies != inv.aliases.size then
    throw <| IO.userError "Incomplete kernel replay."
  for n in inv.safe do
    let some old := env.find? n | throw <| IO.userError s!"Missing original declaration {n}"
    let some fresh := checked.toKernelEnv.find? n |
      throw <| IO.userError s!"Missing replayed declaration {n}"
    unless exactDeclaration old fresh do
      throw <| IO.userError s!"Replayed declaration differs from the original {n}"
  IO.println s!"rechecked-aliases\t{copies}"
  return count

def main (args : List String) : IO Unit := do
  let (grouped, path) ← match args with
    | ["--grouped", path] => pure (true, path)
    | [path] => pure (false, path)
    | _ => throw <| IO.userError "Pass roots.txt or -- --grouped roots.txt."
  let env ← projectEnv
  let inv ← inventory env
  let names ← checkedList path inv
  inspectRoots env inv names grouped
  let count ← replayProject env inv
  IO.println s!"replayed\t{names.size}\t{count}"
