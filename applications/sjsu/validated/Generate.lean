/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import SJSUFull.Taylor.Closed
meta import SJSUFull.Taylor.Closed

/-!
Emit a short, standalone proof using the integer Taylor proposals. Run this
file with Lean, direct its standard output to a temporary file, and have Lean
check that file separately. Generating the text proves nothing by itself.
-/

public section
namespace SJSUSample
open SJSUReplay

private def bodies : List Body := [0,1,2]
private def axes : List Axis := [0,1]
private def slots : List Slot :=
  axes.flatMap fun i => bodies.flatMap fun j => axes.map fun a => (i,j,a)

private def hex (x : Nat) : String := Id.run do
  let digits := x.log2/4 + 1
  let mut out := "0x"
  for i in [:digits] do
    let d := (x >>> (4*(digits-i-1)))%16
    out := out.push (Char.ofNat (if d < 10 then 48+d else 87+d))
  return out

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
  let mut text := s!"private def {id}V0 : Vertex := " ++
    vertex (SJSUTaylor.observe tick) ++ "\n\n"
  let mut path := ""
  for i in [:n] do
    let (d,t) := SJSUTaylor.next tick
    tick := t
    text := text ++ s!"private def {id}J{i} : Input := " ++ jet d ++ "\n\n"
    text := text ++ s!"private def {id}V{i+1} : Vertex := " ++
      vertex (SJSUTaylor.observe tick) ++ "\n\n"
    let label := s!"{id}Step{i}"
    text := text ++ s!"private theorem {label} : Chain test (headRow {q}) 1 " ++
      s!"{id}V{i} {id}V{i+1} :=\n  .one {id}J{i} (by decide +kernel)\n\n"
    path := if i == 0 then label else "(" ++ path ++ ".append " ++ label ++ ")"
  return text ++ s!"private theorem {id}Path : Path test {q} {n} :=\n  " ++
    s!"⟨{id}V0,_,by unfold Begins; decide +kernel,{path}⟩\n\n"

private def start : String :=
  "/-\nCopyright (c) 2026. All rights reserved.\n" ++
  "Released under Apache 2.0 license as described in the file LICENSE.\n-/\nmodule\n" ++
  "public import SJSUFull.PackedInput.Expand\npublic import SJSUFull.PackedInput.Result\n\n" ++
  "/-! Kernel-checked two-sided sample. -/\n\npublic section\nnoncomputable section\n" ++
  "namespace SJSUWords.Sample\nopen SJSUReplay\n\n"

/-- Both directions are required in the generated statement. -/
def render (n : Nat) : String :=
  start ++ direction false n ++ direction true n ++
    s!"theorem checked : Stability {n} :=\n" ++
    "  packed (by decide) (by decide) frontPath backPath\n\n" ++
    "#print axioms checked\n\nend SJSUWords.Sample\n"

end SJSUSample

/-- Write one source file on standard output. The argument counts quarter years. -/
def main (args : List String) : IO Unit := do
  if let [s] := args then
    if let some n := s.toNat? then
      if 0 < n && n ≤ 10 then
        IO.print (SJSUSample.render n)
        return
  throw (IO.userError "expected a number of quarter years in the range 1 to 10")
