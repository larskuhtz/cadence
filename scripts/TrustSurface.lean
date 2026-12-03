/-
Emit the trust boundary of the development as a standalone HTML page,
**derived from the compiled environment** rather than written by hand.

Run by [docs.sh](docs.sh), which redirects stdout to `trust-boundary.html`
next to the generated documentation, so the page inherits its stylesheet and
can link straight into the rendered source of every declaration it names.

Four questions are answered mechanically:

1. What does each end result rest on?     (its axiom footprint, per Lean's kernel)
2. Does this development declare an axiom? (it must not)
3. Which module contracts have no instance? (exactly what is left unproven)
4. What does no machine check at all?      (stated, since it cannot be derived)

Nothing here is a restatement: every row is computed from the `.olean`s that
`lake build` produced, so a claim that has drifted from the code cannot
survive a rebuild of this page.
-/
import Cadence

open Lean Meta Elab Command

/-- Lean's three standard classical axioms — the expected footprint. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The end results: every declaration [Cadence.lean](../Cadence.lean) pins
with `#print axioms`, in its order. Read from the file rather than listed
here, so the page covers whatever the audit root covers. -/
def endResults : IO (List Name) := do
  let names := (← IO.FS.lines "Cadence.lean").toList.filterMap fun line =>
    match line.splitOn " " with
    | ["#print", "axioms", n] => some n.toName
    | _ => none
  if names.isEmpty then
    throw <| IO.userError "Cadence.lean pins no result: its `#print axioms` lines changed form"
  return names

/-- The headline results, shown first: the composed claims, and each module's
full contract instance with Chorus's termination. Each must also be pinned in
[Cadence.lean](../Cadence.lean), or the page is not built. -/
def headlineResults : List Name :=
  [``Cadence.system_positional_log_safety,
   ``Composed.corollary4, ``Composed.corollary4_bounded_termination,
   ``Composed.corollary4_totality,
   ``Composed.boundedConcurrency,
   ``Composed.liveness, ``Composed.liveness_sharp,
   ``Composed.censorship, ``Composed.censorship_sharp,
   ``Chorus.slotConsensusFull, ``Chorus.termination,
   ``Conductor.conductorFull, ``Mvba.mvbaFull]

/-- Contract classes to report on: the state-level fragment and the temporal
level of each paper module. -/
def contractClasses : List Name :=
  [``SlotConsensusSafety, ``SlotConsensusTemporal,
   ``OrchestratorSafety, ``OrchestratorTemporal,
   ``MVBASafety, ``MVBATemporal,
   ``ACSSafety, ``ACSTemporal]

def esc (s : String) : String :=
  s.replace "&" "&amp;" |>.replace "<" "&lt;" |>.replace ">" "&gt;"

/-- Is `m` one of this development's own modules? -/
def isOwnModule (m : Name) : Bool := m == `Cadence || (`Cadence).isPrefixOf m

/-- The modules whose contract instances are **consistency witnesses**, not
implementations: the ideal ACS, a model of the class with global knowledge
and no adversary, and the concrete models that show each claim's premises
hold together. An instance there shows a contract can be met; it does not
discharge it. Matched by prefix, so a witness module's submodules count too.
The guide's [Audit.lean](../docs/guide/CadenceGuide/Audit.lean) keeps the
same list. -/
def witnessModules : List Name :=
  [`Cadence.Conductor.IdealAcs, `Cadence.Composed.Witness,
   `Cadence.Chorus.Witness, `Cadence.Chorus.EmptyWitness,
   `Cadence.Chorus.FinalizationWitness, `Cadence.Mvba.Witness]

def isWitnessModule (m : Name) : Bool := witnessModules.any (·.isPrefixOf m)

/-- The module a declaration was introduced in. -/
def moduleOf (env : Environment) (n : Name) : Option Name :=
  match env.getModuleIdxFor? n with
  | some idx => some env.header.moduleNames[idx.toNat]!
  | none => none

/-- The id the literate renderer gives a declaration: Verso's
`String.sluggify`, which keeps letters, digits, `-` and `_` and replaces
`.` with `___`. That is the whole rule for the plain ASCII names linked from
this page; this script runs without Verso, so it cannot call the original.
[docs.sh](docs.sh) checks the guide's links, which use the original, against
the rendered pages. -/
def sluggify (s : String) : String :=
  String.join (s.toList.map fun c =>
    if c.isAlphanum || c == '-' || c == '_' then c.toString else "___")

/-- The anchors the rendered pages carry, as [docs.sh](docs.sh) stage 2 read
them back from the renderer (`.lake/build/literate/anchors.tsv`): the
declarations with an id of their own, and per module the module-doc blocks
by starting line. Read back rather than predicted, because whether a
declaration gets an id depends on how its command elaborated. -/
structure Anchors where
  defs : NameSet := {}
  sections : NameMap (Array (Nat × String)) := {}

def loadAnchors : IO Anchors := do
  let file : System.FilePath := ".lake/build/literate/anchors.tsv"
  unless ← file.pathExists do
    throw <| IO.userError s!"{file} is missing: scripts/docs.sh writes it before this runs"
  let mut a : Anchors := {}
  for line in (← IO.FS.lines file) do
    match line.splitOn "\t" with
    | ["def", n] => a := { a with defs := a.defs.insert n.toName }
    | ["sec", m, l, id] =>
      let secs := (a.sections.find? m.toName).getD #[] |>.push (l.toNat!, id)
      a := { a with sections := a.sections.insert m.toName secs }
    | _ => pure ()
  return a

/-- A link into the rendered sources: declaration `n` of module
`Cadence.Chorus.Compose` is at `sources/Cadence/Chorus/Compose/#<id>`. This
is what turns the page into a navigation hub rather than a second
inventory. A declaration a Veil command generated (`invariants_of_reachable`,
the `reachable_*` projections) has no id of its own, but its declaration
range names the emitting command, so it links to the module-doc section that
command is in. -/
def declLink (env : Environment) (a : Anchors) (n : Name) : String :=
  match moduleOf env n with
  | some m =>
    let path := String.intercalate "/" (m.components.map toString)
    let sec : Option String := do
      let r ← declRangeExt.find? env n
      let secs ← a.sections.find? m
      (secs.filter (fun (p : Nat × String) => p.1 ≤ r.range.pos.line)).back?.map Prod.snd
    let frag := if a.defs.contains n then s!"#{sluggify n.toString}"
      else (sec.map ("#" ++ ·)).getD ""
    s!"<a href=\"sources/{path}/{frag}\"><code>{esc n.toString}</code></a>"
  | none => s!"<code>{esc n.toString}</code>"

/-- Head constant of a type, after stripping `∀` binders **syntactically**.
Deliberately no `whnf`: this runs over every declaration of the development,
and reducing proof-sized types there costs minutes and overruns the heartbeat
budget. An instance's type always mentions its class at the head already. -/
partial def headSymbol : Expr → Option Name
  | .forallE _ _ b _ => headSymbol b
  | e => e.getAppFn.constName?

/-- The head symbol of every `∀`-binder's type, syntactically. Used to see
whether a declaration that produces a contract instance *consumes* one — i.e.
whether it is an unconditional witness or a conditional join. -/
partial def binderHeads : Expr → List Name
  | .forallE _ t b _ => (match headSymbol t with | some n => [n] | none => []) ++ binderHeads b
  | _ => []

/-- A declaration of this development producing a contract instance, together
with the contract classes it *requires* in order to do so, and whether it sits
in a witness module. An empty requirement list outside the witness modules is
an unconditional instance; a non-empty one is a join, which proves the
contract only relative to the ones it requires; an instance in a witness
module shows the contract can be met and discharges nothing. -/
structure Provider where
  name : Name
  requires : List Name
  witness : Bool

/-- One pass over this development's declarations, grouping those that produce
a contract instance by the class they produce.

Three distinctions matter, and getting any of them wrong overstates the page's
conclusion:

* **Parent projections.** `extends` generates `X.toXSafety`, whose type has
  `XSafety` at the head for *every* `X`. It witnesses nothing, so projections
  are dropped (`getProjectionFnInfo?`).
* **Conditional joins.** `Conductor.orchestratorSafety` produces
  `OrchestratorSafety`, but only when handed an `ACSSafety`. Recorded
  separately rather than counted as a proof.
* **Consistency witnesses.** The ideal ACS produces `ACSSafety` and
  `ACSTemporal` with no requirement, and the composed witness instantiates
  the Conductor at it. Both are models that show the premises can be met
  (`witnessModules`), so they are reported apart and prove no contract.

Two kinds of declaration have a contract at the head without building an
instance of their own, and are left out (`ownInstances`):

* a *transport*, which takes a value of the class it produces
  (`SlotConsensusSafety.castByz`, which restates an instance at an equal
  fault predicate);
* a *derived* instance, whose definition uses another provider of the same
  class: a real one, or, for a witness, any (`Cadence.chorusInstance` is
  `Chorus.slotConsensusSafety` at one configuration, and
  `Composed.Witness.OSI` is `Composed.OS`, itself
  `Conductor.orchestratorSafety`, at the ideal ACS).

Neither rule hides the last real provider of a class. A transport needs an
instance from elsewhere, so it never is the only source of one. A real
provider is hidden only for using another real one, and definitions cannot
refer to each other in a cycle, so every chain of real providers ends at one
that stays listed.

The same rule, in the same words, is `providersOf` in the guide's
[Audit.lean](../docs/guide/CadenceGuide/Audit.lean); the two programs share
no import, so it is kept in both, and a change to one is made in both. -/
def ownInstances (all : Array (Provider × NameSet)) : Array Provider :=
  all.filterMap fun (p, uses) =>
    if all.any (fun (q, _) => q.name != p.name && (!q.witness || p.witness) && uses.contains q.name)
    then none else some p

def providerMap (env : Environment) : Std.HashMap Name (Array Provider) := Id.run do
  let mut m : Std.HashMap Name (Array (Provider × NameSet)) := {}
  for (n, ci) in env.constants.toList do
    if n.isInternalDetail then continue
    if (env.getProjectionFnInfo? n).isSome then continue
    match moduleOf env n with
    | some mod =>
      if isOwnModule mod then
        match ci with
        | .defnInfo _ | .thmInfo _ | .opaqueInfo _ =>
          match headSymbol ci.type with
          | some cls =>
            let heads := binderHeads ci.type
            -- a transport takes the class it produces
            if contractClasses.contains cls && !heads.contains cls then
              let reqs := heads.filter contractClasses.contains
              let uses := match ci.value? with
                | some v => v.getUsedConstants.foldl (·.insert ·) {}
                | none => {}
              m := m.insert cls ((m.getD cls #[]).push (⟨n, reqs.eraseDups, isWitnessModule mod⟩, uses))
          | none => pure ()
        | _ => pure ()
    | none => pure ()
  return m.fold (fun acc cls all => acc.insert cls (ownInstances all)) {}

set_option maxHeartbeats 1000000 in
run_cmd liftTermElabM do
  let env ← getEnv
  let anchors ← loadAnchors
  let provMap := providerMap env
  -- The contracts with a proof: a real provider all of whose requirements
  -- are proven, to a fixpoint (one round per contract suffices).
  let mut provenSet : List Name := []
  for _ in contractClasses do
    for cls in contractClasses do
      if !provenSet.contains cls &&
          (provMap.getD cls #[]).any (fun pr => !pr.witness && pr.requires.all provenSet.contains) then
        provenSet := cls :: provenSet
  let mut o : Array String := #[]
  let p (s : String) : Array String → Array String := fun a => a.push s
  o := p "<!DOCTYPE html><html lang=\"en\"><head><meta charset=\"utf-8\">" o
  o := p "<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">" o
  o := p "<title>The trust boundary — Cadence</title>" o
  -- Self-contained: this page sits beside the rendered sources rather than
  -- inside them, and carries its own styling rather than a link into theirs.
  o := p "<style>
    :root{color-scheme:light dark}
    body{max-width:62rem;margin:0 auto;padding:2rem 1.25rem;line-height:1.55;
         font-family:system-ui,-apple-system,\"Segoe UI\",sans-serif}
    table{border-collapse:collapse;width:100%;margin:1rem 0}
    th,td{text-align:left;padding:.4rem .6rem;border-bottom:1px solid #8884;vertical-align:top}
    th{font-weight:600}
    code{font-size:.92em}
    .ok{color:#137333}.bad{color:#b3261e;font-weight:700}
    .note{opacity:.8;font-size:.94em}
  </style></head><body>" o

  o := p "<h1>The trust boundary</h1>" o
  o := p "<p class=\"note\">Generated from the compiled development by
    <code>scripts/TrustSurface.lean</code>. Every row below is computed from the
    <code>.olean</code>s that <code>lake build</code> produced, not written by
    hand, so a claim that has drifted from the code cannot survive a rebuild of
    this page. Declaration names link into the rendered source.</p>" o

  -- 1. Axiom footprint of every end result.
  o := p "<h2>1. What each end result rests on</h2>" o
  o := p "<p>The end results are every result the audit root,
    <code>Cadence.lean</code>, pins; the headline results, the composed claims and
    each module's contract instance, come first and are repeated in the full
    list. Lean's kernel records, for every theorem, the complete set of axioms
    its proof term uses. The expected set is Lean's three standard classical
    axioms and nothing else — in particular no <code>sorryAx</code>, which is
    what an admitted or stubbed proof shows up as.</p>" o
  let all ← endResults
  for h in headlineResults do
    unless all.contains h do
      throwError s!"{h} is a headline result but Cadence.lean does not pin it"
  -- One row per result; the headline table repeats rows of the full one, so
  -- drift is counted over the full list only.
  let row (r : Name) : MetaM (String × Bool) := do
    let axs ← collectAxioms r
    let extra := axs.filter (fun a => !standardAxioms.contains a)
    let cell :=
      if extra.isEmpty then "<span class=\"ok\">the three standard axioms</span>"
      else
        let names := String.intercalate ", " (extra.toList.map (fun a => esc a.toString))
        s!"<span class=\"bad\">UNEXPECTED: {names}</span>"
    let m := (moduleOf env r).map toString |>.getD "—"
    return (s!"<tr><td>{declLink env anchors r}</td><td><code>{esc m}</code></td><td>{cell}</td></tr>",
      !extra.isEmpty)
  let header := "<table><tr><th>Result</th><th>Module</th><th>Axiom footprint</th></tr>"
  o := p "<h3>The headline results</h3>" o
  o := p header o
  for r in headlineResults do
    o := p (← row r).1 o
  o := p "</table>" o
  o := p "<h3>Every result Cadence.lean pins, in its order</h3>" o
  o := p header o
  let mut drift := 0
  for r in all do
    let (html, bad) ← row r
    if bad then drift := drift + 1
    o := p html o
  o := p "</table>" o
  o := p (if drift == 0 then
      s!"<p>All {all.length} results depend on exactly <code>propext</code>,
         <code>Classical.choice</code> and <code>Quot.sound</code>. The SMT solver
         is not among them: every discharge is reconstructed as a proof term and
         re-checked by the kernel.</p>"
    else s!"<p class=\"bad\">{drift} result(s) carry an unexpected axiom.</p>") o

  -- 2. Axioms this development declares itself.
  o := p "<h2>2. Axioms declared by this development</h2>" o
  let mut own : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if n.isInternalDetail then continue
    if ci matches .axiomInfo _ then
      match moduleOf env n with
      | some m => if isOwnModule m then own := own.push n
      | none => pure ()
  o := p (if own.isEmpty then
      "<p><span class=\"ok\">None.</span> No <code>Cadence.*</code> module declares
       an axiom, so nothing in §1 is satisfied by an assumption introduced here.</p>"
    else
      let names := String.intercalate ", " (own.toList.map (fun n => s!"<code>{esc n.toString}</code>"))
      s!"<p class=\"bad\">{own.size} declared:</p><p>{names}</p>") o

  -- 3. Contracts with and without an instance.
  o := p "<h2>3. Module contracts, and which have no instance</h2>" o
  o := p "<p>Three states are distinguished, and the difference between the last
    two is the point of this table.
    <strong>Proven</strong>: some declaration of this development produces the
    contract outright, or from contracts that are themselves proven.
    <strong>Proven relative to …</strong>: it is produced only when another
    contract is supplied — sound, but it inherits whatever that one assumes.
    <strong>Assumed</strong>: no protocol of this development produces it.
    Because every field of a temporal class is stated over the proven
    fragment's own transitions, that is the complete statement of what is owed;
    there is no second place where these obligations are written down.
    A <strong>consistency witness</strong> is a model that meets the contract —
    the ideal ACS, or one of the concrete models that show a claim's premises
    hold together. It shows the contract can be met, and proves nothing about a
    protocol, so it never makes a contract proven.</p>" o
  o := p "<table><tr><th>Contract</th><th>Unconditional instance</th>\
    <th>Conditional join</th><th>Consistency witness</th><th>Status</th></tr>" o
  for cls in contractClasses do
    if env.contains cls then
      let provs := provMap.getD cls #[]
      let witnesses := provs.filter (·.witness)
      let real := provs.filter (!·.witness)
      let direct := real.filter (·.requires.isEmpty)
      let joins := real.filter (!·.requires.isEmpty)
      -- Three states, and the difference between the last two is the whole
      -- point of the page: a contract can be proven outright, proven only
      -- relative to another contract that is itself assumed, or assumed.
      -- Witnesses are listed but decide nothing. A join whose requirements
      -- are all proven is a proof (`provenSet`): Chorus's instance needs the
      -- MVBA's, which is proven.
      let status :=
        if provenSet.contains cls then "<span class=\"ok\">proven</span>"
        else if !joins.isEmpty then
          let deps := (joins.toList.flatMap (·.requires)).eraseDups
          s!"proven relative to {String.intercalate ", " (deps.map (fun r => s!"<code>{esc r.toString}</code>"))}"
        else "<span class=\"bad\">assumed — no protocol instance</span>"
      let fmt (a : Array Provider) (withReqs : Bool) : String :=
        if a.isEmpty then "—"
        else String.intercalate ", " (a.toList.map fun pr =>
          if withReqs && !pr.requires.isEmpty then
            s!"{declLink env anchors pr.name} <span class=\"note\">(given \
              {String.intercalate ", " (pr.requires.map (fun r => s!"<code>{esc r.toString}</code>"))})</span>"
          else declLink env anchors pr.name)
      o := p s!"<tr><td>{declLink env anchors cls}</td><td>{fmt direct false}</td>\
        <td>{fmt joins true}</td><td>{fmt witnesses false}</td><td>{status}</td></tr>" o
  o := p "</table>" o
  o := p "<p>The ACS is an assumed module: the paper leaves its protocol open, so
    <code>ACSSafety</code> and <code>ACSTemporal</code> have no protocol
    instance, and every contract proven from them is proven relative to them.
    The ideal ACS (<code>Cadence.IdealAcs</code>) is their consistency witness:
    it shows the two classes can be met together.</p>" o
  o := p "<p><code>MVBATemporal</code>'s instance, <code>Mvba.mvbaTemporal</code>, is
    proven from named hypotheses that are classes and a schedule, not
    contracts: finitely many validators, an honest supermajority, the view
    order's enumeration, a correct leader in every <code>k</code> consecutive
    views, and a cancellative, Archimedean time theory. It is at
    <code>mvbaSafety th</code>, the fragment the composed system runs, so the
    MVBA there is a full <code>MVBA</code> (<code>Mvba.mvbaFull</code>).
    One concrete model meets all of those hypotheses and the caller's
    antecedents at once (<code>Mvba.timedTermination_premises_satisfiable</code>),
    and the premises of the untimed <code>Mvba.termination</code> too
    (<code>Mvba.termination_premises_satisfiable</code>).</p>" o

  -- 4. What no machine checks.
  o := p "<h2>4. What no machine checks</h2>" o
  o := p "<p>Three things sit above the kernel and are believed rather than
    derived. This page cannot certify them; they are listed so that the boundary
    is complete.</p>
    <ol>
    <li><strong>The locality rules.</strong> A correct validator's action reads
      its own records, messages in positive position only, global time and
      configuration, and writes its own records and messages under its own
      name. Veil does not enforce this, and a violation would not fail the
      build; every action is checked against the rules by hand
      (<code>docs/Locality.md</code>).</li>
    <li><strong>The two bridges</strong>, the MVBA certificate bridge and the
      ACS median bridge, each interpreting a contract's parameter in the
      consumer's own vocabulary (<code>docs/CompositionContracts.md</code>
      §7).</li>
    <li><strong>The tooling</strong>: Lean's kernel, Veil's verification-condition
      generation, and the model checker where it is used. The solver's
      <code>sat</code> verdicts are taken as given too, and only in the
      <code>sat trace</code> sanity checks of the model files: a check that a
      model can reach some state. No theorem uses them, and a wrong verdict
      could only make such a check pass when it should not; that the claims'
      premises can hold is shown by Lean-proven witness theorems
      (<code>docs/Architecture.md</code> §4 item 7).</li>
    </ol>" o

  o := p "</body></html>" o
  IO.println (String.intercalate "\n" o.toList)
