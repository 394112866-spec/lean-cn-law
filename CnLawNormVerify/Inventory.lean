import Lean

/-!
Inventory standard explicit theorem declarations from the compiled environment.

The Python verifier imports this tool and every project source module before
running `collectInventory`. Lean supplies the canonical declaration names and
source ranges; its own parser identifies `theorem` commands. Compiler-generated
theorems without declaration ranges and structure projections are outside this
explicit-declaration inventory. Arbitrary theorem-generating command macros are
not part of the supported source format.
-/

namespace CnLawAudit

open Lean Elab Command

/-- AI: Read only the known grammar's explicit command slots. The fixture
inventory imports Lean alone, so these parser names are data rather than imports.
An unknown article shape fails closed; term quotations are never traversed. -/
private def articleSourceCommands? (cmd : Syntax) : Option (Array Syntax) := do
  guard (cmd.isOfKind `CnLaw.Syntax.formalizedArticleCmd &&
    cmd.getArgs.size == 6 && cmd[0].getAtomVal == "formalized_article" && cmd[4].getAtomVal == "where")
  let mut setupCommands := #[]
  let mut clauseCommands := #[]
  for item in cmd[5].getArgs do
    match item.getKind with
    | `CnLaw.Syntax.«articleSentenceSpecSyntax_context{_}» =>
      guard (item.getArgs.size == 4 && item[0].getAtomVal == "syntax_context")
      setupCommands := setupCommands ++ item[2].getArgs
    | `CnLaw.Syntax.«articleSentenceSpecSyntax_clause_Subreadings_by_Syntax_bindings_=>_» =>
      guard (item.getArgs.size == 6 && item[0].getAtomVal == "syntax_clause" && item[4].getAtomVal == "=>")
      clauseCommands := clauseCommands.push item[5]
    | `CnLaw.Syntax.articleTimelineSpec =>
      guard (item.getArgs.size == 8 && item[0].getAtomVal == "syntax_tree" &&
        item[4].getAtomVal == "using_history" && item[6].getAtomVal == ":=")
    | `CnLaw.Syntax.articleTreeSpec =>
      guard (item.getArgs.size == 19 && item[0].getAtomVal == "syntax_tree" && item[17].getAtomVal == ":=")
      let derivedModel := item[4]
      unless derivedModel.getArgs.isEmpty do
        guard (derivedModel.getArgs.size == 16 &&
          derivedModel[0].getAtomVal == "deriving_model" &&
          derivedModel[11].getAtomVal == "from_nodes" &&
          derivedModel[13].getAtomVal == "with_value")
        let specialized := derivedModel[15]
        unless specialized.getArgs.isEmpty do
          guard (specialized.getArgs.size == 2 && specialized[0].getAtomVal == "review_at")
      let review := item[11]
      unless review.getArgs.isEmpty do
        guard (review.getArgs.size == 2 && review[0].getAtomVal == "review_using")
    | _ => none
  -- AI: Match macro execution order so section scoping is checked correctly.
  return setupCommands ++ clauseCommands

/-- Track the option scope of supported commands. A `mutual` block handles its own options. -/
private partial def checkRecDepthCommand (path : System.FilePath) (fileMap : FileMap)
    (depth : Nat) (cmd : Syntax) : IO Nat := do
  if let some children := articleSourceCommands? cmd then
    let mut localDepth := depth
    for child in children do
      localDepth ← checkRecDepthCommand path fileMap localDepth child
    return depth
  match cmd.getKind with
  | ``Parser.Command.set_option =>
    if depth == 0 && cmd[1].getId == `maxRecDepth then
      let some start := cmd.getPos?
        | throw <| IO.userError s!"{path}: module-level set_option maxRecDepth has no source position"
      let pos := fileMap.toPosition start
      throw <| IO.userError
        s!"{path}:{pos.line}:{pos.column + 1}: module-level set_option maxRecDepth is forbidden"
    return depth
  | ``Parser.Command.namespace => return depth + cmd[1].getId.getNumParts
  | ``Parser.Command.section => return depth + max 1 cmd[2][0].getId.getNumParts
  | ``Parser.Command.end => return depth - max 1 cmd[1][0].getId.getNumParts
  | ``Parser.Command.in =>
    -- Lean expands `a in b` to an unnamed section containing both commands.
    let depth ← checkRecDepthCommand path fileMap (depth + 1) cmd[0]
    let depth ← checkRecDepthCommand path fileMap depth cmd[2]
    return depth - 1
  | _ => return depth

/-- Parse commands and check that none overrides the module's recursion limit. -/
private def parseCheckedFile (env : Environment) (path : System.FilePath) :
    IO (String × Array Syntax) := do
  -- Match the source positions used by compiled declarations.
  let source := (← IO.FS.readFile path).replace "\r\n" "\n"
  let parsed ← Parser.testParseModule env path.toString source
  let commands := parsed[1].getArgs
  let fileMap := source.toFileMap
  let mut depth := 0
  for cmd in commands do
    depth ← checkRecDepthCommand path fileMap depth cmd
  return (source, commands)

/-- The supported command subset contains no user-defined command elaborators. -/
private partial def theoremSpans (cmd : Syntax) (replay : Bool := false) (attributeMetadata : Bool := false)
    (compatibilityMetadata : Bool := false) (syntaxModule : Name := .anonymous) :
    Except String (Array (Nat × Nat)) := do
  let kind := cmd.getKind
  if attributeMetadata && kind == ``Parser.Command.initialize then return #[]
  -- AI: Recognize only the project-owned grammar registrations and rule targets.
  let articleGrammar := syntaxModule == `CnLaw.Syntax.Article
  let clauseGrammar := syntaxModule == `CnLaw.Syntax.Sentence
  let editionGrammar := syntaxModule == `CnLaw.Syntax.EditionRegistry
  let actionGrammar := syntaxModule == `CnLaw.Semantics.Shared.ActionVocabulary
  if kind == ``Parser.Command.syntax then
    let keyword := ((cmd[7][0][0].isStrLit?).getD "").trimAscii.toString
    let category := cmd[9].getId
    if (articleGrammar && ((category == `articleSentenceSpec &&
        ["syntax_clause", "syntax_tree", "syntax_context"].contains keyword) ||
        (category == `articleStaticModelSpec && ["defining_model", "compose_model"].contains keyword) ||
        (category == `command && keyword == "formalized_article") ||
        (category == `term && ["model_word", "model_phrase", "source_named", "node_version"].contains keyword))) ||
      (articleGrammar && category == `articleEditionScope && ["at", "retained_from"].contains keyword) ||
      (clauseGrammar && category == `command && keyword == "reviewed_clause") ||
      (actionGrammar && ((category == `actionNamingRow && keyword == "") ||
        (category == `command && keyword == "shared_action_names"))) ||
      (editionGrammar && ((category == `editionIdentityRow && keyword == "|") ||
        (category == `editionHistoryAlias && keyword == "legacy_suffix") ||
        (category == `editionDatePair && keyword == "(") ||
        (category == `editionDateGroup && keyword == "") ||
        (category == `command && ["edition_keys", "edition_family"].contains keyword))) then return #[]
  if kind == ``Parser.Command.syntaxCat &&
      ((actionGrammar && cmd[2].getId == `actionNamingRow) || (articleGrammar && [`articleSentenceSpec, `articleStaticModelSpec, `articleEditionScope].contains cmd[2].getId) ||
       (editionGrammar && #[`editionIdentityRow, `editionHistoryAlias, `editionDatePair, `editionDateGroup].contains cmd[2].getId)) then return #[]
  if kind == `Lean.Parser.Command.macro_rules then
    let alternatives := cmd[5][0].getArgs
    if !alternatives.isEmpty && alternatives.all (fun alt =>
      let pattern := alt[1][0]
      let keyword := (Syntax.getQuotContent pattern)[0].getAtomVal
      (articleGrammar && ["formalized_article", "node_version"].contains keyword) ||
        (clauseGrammar && keyword == "reviewed_clause") ||
        (actionGrammar && keyword == "shared_action_names") || (editionGrammar && ["edition_keys", "edition_family"].contains keyword)) then
      return #[]
  -- AI: The one inline term macro spells and projects the same ClauseField.
  if syntaxModule == `CnLaw.Kernel.LegalModel.EditionBindings &&
      kind == `Lean.Parser.Command.macro && cmd.getArgs.size == 9 &&
      cmd[7].getArgs.size == 2 && cmd[7][0][1][0].isStrLit? == some "clause_field " &&
      cmd[7][1][0][0].getId == `field && cmd[7][1][1][0].getId == `ident &&
      cmd[8][1].getId == `term &&
      (Syntax.getQuotContent cmd[8][3][0])[0].getId == `ClauseField.mk then return #[]
  if articleGrammar && kind == ``Parser.Command.initialize && cmd[2][0].getId == `articleProjectionTag then
    return #[]
  if let some children := articleSourceCommands? cmd then
    let mut result := #[]
    for child in children do
      result := result ++ (← theoremSpans child replay attributeMetadata compatibilityMetadata syntaxModule)
    return result
  -- AI: Exact DSL command kinds that emit typed definitions/aliases, not proofs.
  if (kind == `CnLaw.LegalModel.«commandReviewed_clause_:_Of_At.Retained_In_As_Aliases_by_edition_With_review_adapter_:=_» &&
      cmd.getArgs.size == 19 && cmd[0].getAtomVal == "reviewed_clause") ||
     (kind == `CnLaw.LegalModel.«commandReviewed_clause_:_Of_temporal_At.Retained_In_As_Aliases_by_edition_Syntax_subject_:=Fun_=>_» &&
      cmd.getArgs.size == 23 && cmd[0].getAtomVal == "reviewed_clause") ||
     (kind == `CnLaw.Edition.commandEdition_keys_For_Deprecated_aliases_Where_ &&
      cmd.getArgs.size == 7 && cmd[0].getAtomVal == "edition_keys") ||
     (kind == `CnLaw.Edition.editionsCmd && cmd[0].getAtomVal == "edition_family") ||
     (actionGrammar && kind == `CnLaw.Semantics.Shared.ActionVocabulary.sharedActionNamesCmd &&
        cmd[0].getAtomVal == "shared_action_names") ||
     kind == ``Parser.Command.guardCmd then return #[]
  -- Lean's built-in module deprecation records metadata only; unlike an
  -- arbitrary command elaborator it cannot introduce a theorem.
  if kind == ``Parser.Command.deprecated_module then return #[]
  -- These two compatibility modules export aliases of canonical declarations,
  -- not new constants/proofs. Keeping actual Lean aliases also preserves the
  -- downstream simplifier's original names rather than inserting reducible wrappers.
  if compatibilityMetadata && kind == ``Parser.Command.export then return #[]
  -- The designated metadata module may declare the argument grammar of its
  -- auxiliary classification, versioned-mapping and deferral request attributes, not new
  -- theorem/command elaborators.
  if attributeMetadata && kind == ``Parser.Command.syntax &&
      #[`legal_auxiliary, `legal_versioned_mapping, `legal_versioned_components, `norm_verify_defer].contains cmd[5][0][3].getId &&
      cmd[9].getId == `attr then return #[]
  if kind == ``Parser.Command.declaration then
    let decl := cmd[1]
    if decl.isOfKind ``Parser.Command.theorem then
      if cmd[0][2][0].isOfKind ``Parser.Command.private then return #[]
      let some span := decl[1][0].getRange?
        | throw "Theorem declaration has no identifier source range"
      return #[(span.start.byteIdx, span.stop.byteIdx)]
    unless #[``Parser.Command.definition, ``Parser.Command.abbrev, ``Parser.Command.opaque,
        ``Parser.Command.instance, ``Parser.Command.example, ``Parser.Command.inductive,
        ``Parser.Command.classInductive, ``Parser.Command.structure].contains decl.getKind do
      throw s!"Unsupported declaration command: {decl.getKind}"
    return #[]
  if kind == ``Parser.Command.mutual then
    let mut result := #[]
    for child in cmd[1].getArgs do result := result ++ (← theoremSpans child replay attributeMetadata compatibilityMetadata syntaxModule)
    return result
  if kind == ``Parser.Command.in then
    return (← theoremSpans cmd[0] replay attributeMetadata compatibilityMetadata syntaxModule) ++ (← theoremSpans cmd[2] replay attributeMetadata compatibilityMetadata syntaxModule)
  if replay && #[``Parser.Command.eval, ``Parser.Command.evalBang, ``Parser.Command.check,
      ``Parser.Command.guardCmd].contains kind then
    return #[]
  unless #[``Parser.Command.moduleDoc, ``Parser.Command.namespace, ``Parser.Command.section,
      ``Parser.Command.end, ``Parser.Command.eoi, ``Parser.Command.open,
      ``Parser.Command.variable, ``Parser.Command.universe, ``Parser.Command.set_option,
      ``Parser.Command.attribute, ``Parser.Command.include, ``Parser.Command.omit].contains kind do
    throw s!"Unsupported source command for theorem inventory: {kind}"
  return #[]

/-- Replays may use anonymous assertions and private helpers. Public theorems must be audited. -/
def checkReplayDeclarations (env : Environment) (paths : Array System.FilePath) : IO Unit := do
  for path in paths do
    let (source, commands) ← parseCheckedFile env path
    for cmd in commands do
      match theoremSpans cmd (replay := true) with
      | .error message => throw <| IO.userError s!"{path}: {message}"
      | .ok spans =>
        if let some (start, _) := spans[0]? then
          let pos := source.toFileMap.toPosition ⟨start⟩
          throw <| IO.userError <| s!"{path}:{pos.line}:{pos.column + 1}: public theorem in judgment replay. " ++
            "Move it to an audited module or use an anonymous example."

/-- Read an audit manifest using Lean's parser, without executing its commands. -/
def parseAudit (env : Environment) (auditPath : System.FilePath) : IO (Array Name) := do
  let (_, commands) ← parseCheckedFile env auditPath
  let mut audited := #[]
  for cmd in commands do
    if cmd.isOfKind ``Parser.Command.moduleDoc || cmd.isOfKind ``Parser.Command.eoi then
      continue
    unless cmd.isOfKind ``Parser.Command.printAxioms do
      throw <| IO.userError s!"Unsupported command in axiom audit manifest: {cmd.getKind}"
    let name := cmd[2].getId
    audited := audited.push <| name.replacePrefix `_root_ .anonymous
  return audited

/-- Emit one JSON inventory of explicit public theorems and active audit commands. -/
def collectInventory (root : System.FilePath) (modules : Array Name)
    (auditPath : System.FilePath) (replayPaths : Array System.FilePath := #[]) : CommandElabM Unit := do
  let env ← getEnv
  liftIO <| checkReplayDeclarations env replayPaths
  let mut sources : Std.HashMap Name String := {}
  let mut expectedSpans : Std.HashMap Name (Array (Nat × Nat)) := {}
  for mod in modules do
    unless env.header.moduleNames.contains mod do
      throwError "Project source module was not imported for inventory: {mod}"
    let path := (mod.components.foldl (fun path part => path / part.getString!) root).addExtension "lean"
    let (source, commands) ← liftIO <| parseCheckedFile env path
    sources := sources.insert mod source
    let mut spans := #[]
    for cmd in commands do
      match theoremSpans cmd (attributeMetadata := mod == `CnLaw.Kernel.LegalModel.Attributes)
        (compatibilityMetadata := mod == `CnLaw.Kernel.TemporalValidity ||
          mod == `CnLaw.Generated.DatedReferenceData) (syntaxModule := mod) with
      | .error message => throwError "{mod}: {message}"
      | .ok found => spans := spans ++ found
    expectedSpans := expectedSpans.insert mod spans

  let mut entries : Array (Name × Name) := #[]
  let mut coveredSpans : Std.HashMap Name (Array (Nat × Nat)) := {}
  let mut ignoredWithoutRange := 0
  for (name, ci) in env.constants.toList do
    -- The one attribute-registration module may use initialize, but it must not
    -- produce any theorem or axiom (including private or generated ones).
    if let some idx := env.getModuleIdxFor? name then
      if env.header.moduleNames[idx.toNat]! == `CnLaw.Kernel.LegalModel.Attributes then
        if ci.isTheorem || (match ci with | .axiomInfo _ => true | _ => false) then
          throwError "Attribute metadata module must not produce theorem or axiom: {name}"
    unless ci.isTheorem && !isPrivateName name && !env.isProjectionFn name do
      continue
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless modules.contains mod do continue
    let some ranges ← findDeclarationRangesCore? name
      | ignoredWithoutRange := ignoredWithoutRange + 1
        continue
    let source := sources[mod]!
    let fileMap := source.toFileMap
    let span := ((fileMap.ofPosition ranges.selectionRange.pos).byteIdx,
      (fileMap.ofPosition ranges.selectionRange.endPos).byteIdx)
    unless expectedSpans[mod]!.contains span do
      throwError "Public theorem {name} in {mod} has no corresponding explicit source declaration"
    let bytes := source.toUTF8.extract
      (fileMap.ofPosition ranges.range.pos).byteIdx
      (fileMap.ofPosition ranges.range.endPos).byteIdx
    let some snippet := String.fromUTF8? bytes
      | throwError "Invalid UTF-8 declaration range for {name} in {mod}"
    match Parser.runParserCategory env `command snippet with
    | .error message =>
        throwError "Could not parse declaration range for {name} in {mod}: {message}"
    | .ok stx =>
        unless stx.isOfKind ``Parser.Command.declaration &&
            stx[1].isOfKind ``Parser.Command.theorem do
          throwError "Unsupported public theorem declaration for {name} in {mod}: {stx.getKind}"
        entries := entries.push (name, mod)
        coveredSpans := coveredSpans.insert mod ((coveredSpans.getD mod #[]).push span)

  for mod in modules do
    for span in expectedSpans[mod]! do
      unless (coveredSpans.getD mod #[]).contains span do
        throwError "Explicit theorem in {mod} at byte {span.1} is missing from the compiled inventory"

  let sortedEntries := entries.qsort fun a b => a.1.toString < b.1.toString
  let theorems := sortedEntries.map fun (name, mod) => Json.mkObj [
    ("name", toJson name.toString), ("module", toJson mod.toString)]
  let audited ← liftIO <| parseAudit env auditPath
  let result := Json.mkObj [
    ("theorems", toJson theorems),
    ("audited", toJson <| audited.map Name.toString),
    ("ignored_without_range", toJson ignoredWithoutRange)]
  liftIO <| IO.println result.compress

end CnLawAudit
