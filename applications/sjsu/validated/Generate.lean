/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import SJSUFull.Taylor.Closed
meta import SJSUFull.Taylor.Closed

/-!
Propose integers for two planar trajectories. The default example writes a
single proof to standard output. The modules command splits longer proofs
into separate files. Lean must then check the generated sources.
-/

public section
namespace SJSUSample
open SJSUReplay

private def bodies : List Body := [0,1,2]
private def axes : List Axis := [0,1]
private def slots : List Slot :=
  axes.flatMap fun i => bodies.flatMap fun j => axes.map fun a => (i,j,a)

private def hex (x : Nat) : String := Id.run do
  let chunks := x.log2/64 + 1
  let mut out := "0x".toUTF8
  for i in [:chunks] do
    let mut word := (x >>> (64*(chunks-i-1))).toUInt64
    for _ in [:16] do
      let d := (word >>> 60).toUInt8
      if out.size > 2 || d != 0 then
        out := out.push (if d < 10 then 48+d else 87+d)
      word := word <<< 4
  return if out.size == 2 then "0x0" else String.fromUTF8! out

private def word (bits : Nat) (a : List Int) : String :=
  let encoded := a.foldr (fun x z => (z <<< bits) + (x+2^(bits-1)).toNat) 0
  hex encoded

private def block (s : String) (rows : List String) : String :=
  let sep := if s == "six" then " " else "\n    "
  "(" ++ s ++ sep ++ String.intercalate sep rows ++ ")"

private def vertex (v : Vertex) : String :=
  let rows := fun m : Matrix => slots.flatMap fun i => slots.map (m i)
  let obs := bodies.flatMap fun i => let o := v.obs i; [o.w,o.a,o.e]
  block "node" [word 168 (slots.map v.z),word 104 (rows v.f),word 64 (rows v.inv),
    toString v.b,toString v.p,word 104 obs]

private def coord (bits : Nat) (t : Track) : String :=
  block "six" (bodies.flatMap fun i => axes.map fun a => word bits (t i a))

private def edge (r : Edge) : String :=
  let s := (r.s.take 73).map (fun a : Int => a >>> 160)
  block "interactionData" [word 171 s,word 163 r.w,word 100 (r.j 0 0),
    word 100 (r.j 0 1),word 100 (r.j 1 1)]

private def jet (d : Jet) : String :=
  let y := block "twelve" (slots.map fun i => coord 100 (d.y i))
  let pairs := [d.pair 0 1,d.pair 0 2,d.pair 1 2]
  block "proposed" ([coord 166 d.x,y] ++ (bodies.map d.sun ++ pairs).map edge)

private def direction (rev : Bool) (n : Nat) : String := Id.run do
  let q := toString rev
  let id := if rev then "back" else "front"
  let mut tick := SJSUTaylor.origin rev
  let mut text := s!"private noncomputable def {id}V0 : Vertex := " ++
    vertex (SJSUTaylor.observe tick) ++ "\n\n"
  let mut path := ""
  for i in [:n] do
    let (d,t) := SJSUTaylor.next tick
    tick := t
    text := text ++ s!"private noncomputable def {id}J{i} : Input := " ++ jet d ++ "\n\n"
    text := text ++ s!"private noncomputable def {id}V{i+1} : Vertex := " ++
      vertex (SJSUTaylor.observe tick) ++ "\n\n"
    let label := s!"{id}Step{i}"
    text := text ++ s!"private theorem {label} : Chain SJSUFast.check (headRow {q}) 1 " ++
      s!"{id}V{i} {id}V{i+1} :=\n  .one {id}J{i} (by decide +kernel)\n\n"
    path := if i == 0 then label else "(" ++ path ++ ".append " ++ label ++ ")"
  return text ++ s!"private theorem {id}Path : Path SJSUFast.check {q} {n} :=\n  " ++
    s!"⟨{id}V0,_,by unfold Begins; decide +kernel,{path}⟩\n\n"

private def start : String :=
  "/-\nCopyright (c) 2026. All rights reserved.\n" ++
  "Released under Apache 2.0 license as described in the file LICENSE.\n-/\nmodule\n" ++
  "public import SJSUFull.Fast.Result\n\n" ++
  "/-! Kernel-checked two-sided sample. -/\n\npublic section\nnoncomputable section\n" ++
  "namespace SJSUWords.Sample\nopen SJSUReplay\n\n"

/-- Both directions are required in the generated statement. -/
def render (n : Nat) : String :=
  start ++ direction false n ++ direction true n ++
    s!"theorem checked : Stability {n} :=\n" ++
    "  SJSUFast.packed (by decide) (by decide) frontPath backPath\n\n" ++
    "#print axioms checked\n\nend SJSUWords.Sample\n"
/- Each file exports only its length and endpoints. The step data do not
occur in the public statements, so the next file can import a small proof. -/
private structure Span where
  name : String
  size : Nat
  left : String
  right : String

private def label (rev : Bool) (k n : Nat) : String :=
  (if rev then "B" else "F") ++ toString k ++ "N" ++ toString n

private def pairUp : List String → List String
  | [] => []
  | [x] => [x]
  | x :: y :: xs => ("(" ++ x ++ ".append " ++ y ++ ")") :: pairUp xs

private def join (xs : List String) : String := Id.run do
  let mut terms := xs
  for _ in [:xs.length] do
    if terms.length ≤ 1 then break
    terms := pairUp terms
  return terms.headD ""

private def header (moduleName : String) (deps : List String) : String :=
  "/-\nCopyright (c) 2026. All rights reserved.\n" ++
  "Released under Apache 2.0 license as described in the file LICENSE.\n-/\nmodule\n" ++
  "public import SJSUFull." ++ moduleName ++ "\n" ++
  String.join (deps.map fun s => "import Orbits." ++ s ++ "\n") ++
  "\n/-! Part of a two-sided proof generated by Generate.lean. -/\n\n" ++
  "public section\nnoncomputable section\nnamespace SJSUWords.Orbits\nopen SJSUReplay\n\n"

private def footer : String := "\nend SJSUWords.Orbits\n"

private def statement (p : Span) (rev : Bool) (terms : List String) : String :=
  s!"theorem path{p.name} : Chain SJSUFast.check (headRow {rev}) {p.size}\n" ++
  s!"  {p.left}\n  {p.right} :=\n  {join terms}\n\n#print axioms path{p.name}\n" ++ footer

private def output (dir : System.FilePath) (name text : String) : IO Unit := do
  IO.FS.writeFile (dir / "Orbits" / (name ++ ".lean")) text
  IO.FS.withFile (dir / "order") .append fun h => h.putStrLn name

private def leaf (dir : System.FilePath) (rev : Bool) (k n : Nat) (x : SJSUTaylor.Tick) :
    IO (SJSUTaylor.Tick × Span) := do
  let mut t := x
  let first := vertex (SJSUTaylor.observe x)
  let mut last := first
  let mut text := header "Fast.Tests" [] ++
    s!"private noncomputable def v0 : Vertex := {first}\n\n"
  for i in [:n] do
    let (a,t') := SJSUTaylor.next t
    t := t'
    last := vertex (SJSUTaylor.observe t)
    text := text ++ s!"private noncomputable def j{i} : Input := " ++ jet a ++ "\n\n"
    text := text ++ s!"private noncomputable def v{i+1} : Vertex := {last}\n\n"
  for i in [:n] do
    text := text ++ s!"private theorem part{i} : Chain SJSUFast.check (headRow {rev}) " ++
      s!"1 v{i} v{i+1} :=\n  .one j{i} (by decide +kernel)\n\n"
  let p : Span := ⟨label rev k n,n,first,last⟩
  output dir p.name (text ++ statement p rev ((List.range n).map fun i => s!"part{i}"))
  return (t,p)

private def group (dir : System.FilePath) (rev : Bool) (k n : Nat) (pieces : List Span) :
    IO Span := do
  let some first := pieces.head? | throw (IO.userError "empty list of segments")
  if pieces.length == 1 then return first
  let p : Span := ⟨label rev k n,n,first.left,(pieces.getLast?.getD first).right⟩
  let deps := pieces.map (·.name)
  output dir p.name <| header "Fast.Tests" deps ++ statement p rev (deps.map ("path" ++ ·))
  return p

private def extend (dir : System.FilePath) (rev : Bool) (k n : Nat)
    (x : SJSUTaylor.Tick) : IO (SJSUTaylor.Tick × Span) := do
  let mut t := x
  let mut parts := #[]
  for i in [:n:10] do
    let (t',p) ← leaf dir rev (k+i) (min 10 (n-i)) t
    t := t'
    parts := parts.push p
  let total ← group dir rev k n parts.toList
  return (t,total)
private def initial (rev : Bool) (n : Nat) (parts : List Span) : IO String := do
  let some first := parts.head? | throw (IO.userError "no initial segment")
  let name := (if rev then "back" else "front") ++ toString n
  let proof := join (parts.map fun p => "path" ++ p.name)
  return s!"theorem {name} : Path SJSUFast.check {rev} {n} :=\n" ++
    s!"  ⟨{first.left},_,by unfold Begins; decide +kernel,{proof}⟩\n\n#print axioms {name}\n\n"

private def result (n : Nat) (paths : String) : String :=
  header "Fast.Result" [paths] ++
    "open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords\n\n" ++
    s!"theorem checked{n} : Stability {n} :=\n" ++
    s!"  SJSUFast.packed (by decide) (by decide) front{n} back{n}\n\n" ++
    s!"theorem center{n} : Method.Result (years {n}) (fromPhysical l ν c center) :=\n" ++
    s!"  checked{n}.exactOrbit\n\n" ++
    s!"theorem physical{n} " ++ "{z : Canonical.Phase 2}\n" ++
    "    (h : ‖Canonical.input l μ ν z-center‖ ≤ 1/10^21) :\n" ++
    s!"    Method.Result (years {n}) z := checked{n}.physical z h\n\n" ++
    s!"theorem canonical{n} " ++ "{z : Canonical.Phase 2} (h : ‖z-anchor‖ ≤ 7/10^24) :\n" ++
    s!"    Method.Result (years {n}) z := checked{n}.canonical z h\n\n" ++
    s!"#print axioms checked{n}\n#print axioms center{n}\n" ++
    s!"#print axioms physical{n}\n#print axioms canonical{n}\n" ++ footer

private def conclusion (n : Nat) (name : String) : String :=
  header "Kepler.NoCrossing" [name] ++
    "open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords\n\n" ++
    s!"theorem joint{n} " ++ "{z : Canonical.Phase 2}\n" ++
    "    (h : ‖Canonical.input l μ ν z-center‖ ≤ 1/10^21) :\n" ++
    s!"    SJSULP.Joint z (l*(-years {n})) (l*years {n}) :=\n" ++
    s!"  SJSULP.joint (physical{n} h)\n\n" ++
    s!"theorem separation{n} " ++ "{z : Canonical.Phase 2} (h : ‖z-anchor‖ ≤ 7/10^24) :\n" ++
    s!"    SJSULP.NoCrossing z (l*years {n}) :=\n" ++
    s!"  SJSULP.noCrossing (canonical{n} h) (by rw [mul_neg]) le_rfl\n\n" ++
    s!"#print axioms joint{n}\n#print axioms separation{n}\n" ++ footer

private def assemble (dir : System.FilePath) (n : Nat) (p q : List Span) : IO Unit := do
  let name := "Paths" ++ toString n
  let r := "Result" ++ toString n
  let h ← initial false n p
  let g ← initial true n q
  output dir name (header "Fast.Tests" ((p ++ q).map (·.name)) ++ h ++ g ++ footer)
  output dir r (result n name)
  output dir ("Bounds" ++ toString n) (conclusion n r)

/-- Emit proof files in a new, empty working directory. Every name in
the order file corresponds to a module under Orbits. -/
def modules (dir : System.FilePath) (n : Nat) : IO Unit := do
  unless (← dir.readDir).isEmpty do throw (IO.userError "expected an empty directory")
  IO.FS.createDir (dir / "Orbits")
  let mut x := SJSUTaylor.origin false
  let mut y := SJSUTaylor.origin true
  let mut p := #[]
  let mut q := #[]
  for k in [:n:100] do
    let m := min 100 (n-k)
    let (a,h) ← extend dir false k m x
    let (b,g) ← extend dir true k m y
    x := a
    y := b
    p := p.push h
    q := q.push g
    let index := k+m
    if k == 0 || index == n || index%400 == 0 then
      assemble dir index p.toList q.toList
      IO.println s!"Proposed {index} steps in each direction. Checking is separate."

end SJSUSample

/-- Write a small example to standard output or split a longer proof into modules.
Both modes take a number of quarter years per direction. -/
def main (args : List String) : IO Unit := do
  match args with
  | [s] =>
    if let some n := s.toNat? then
      if 0 < n && n ≤ 10 then
        IO.print (SJSUSample.render n)
        return
  | ["modules",s,path] =>
    if let some n := s.toNat? then
      if 0 < n && n ≤ 10000 then
        SJSUSample.modules path n
        return
  | _ => pure ()
  throw (IO.userError "expected 1 to 10 or 'modules N DIR' with N from 1 to 10000")
