/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import SJSUFull.Taylor.Proposals
import SJSUFull.TenGyr.Rules
meta import SJSUFull.Taylor.Proposals
meta import SJSUFull.TenGyr.Rules

/-!
Cheap diagnostics before launching a long replay. The first mode checks
the prescribed vertices only. The second runs the direct proposal for one
piece and locates the first failed step. Neither mode emits proof objects.
-/

public section
namespace SJSUCheckpoints
open SJSUTaylor SJSUReplay SJSUFeed

private def rules (m : String) : IO Rules := do
  match m with
  | "10" => return ten
  | "100" => return long Giga.hundred
  | "1000" => return long Giga.billion
  | "1000r" => return long ⟨400000,26000000000⟩
  | "10000" => return tenGyr
  | _ => throw (IO.userError "expected 10, 100, 1000, 1000r or 10000")

private def showVertex (v : Vertex) : String :=
  let orbits := all3 fun i => Ten.observation v.z i (v.obs i)
  s!"B={v.b}/2^96 P={v.p}/2^32 inverse_test={invertible v} orbital_tests={orbits}"

private def verifyVertex (r : Rules) (rev : Bool) (k : Nat) (v : Vertex) : IO Unit := do
  if k == 0 && !Ten.origin rev v then
    throw (IO.userError "incorrect signed epoch")
  unless r.vertex v do
    throw (IO.userError s!"vertex failed at tick {k} {showVertex v}")

private def read (h : IO.FS.Handle) (i : Nat) : IO Tick := do
  let data ← h.read 2592
  unless data.size == 2592 do throw (IO.userError s!"incomplete row {i}")
  return readSeed data

private def scan (r : Rules) (rev : Bool) (n unit : Nat) (path : String) : IO Unit := do
  let h ← IO.FS.Handle.mk path .read
  let mut b := 0
  let mut p := 0
  let mut ib := 0
  let mut ip := 0
  for i in [:n+1] do
    let v := observe (← read h i)
    verifyVertex r rev (i*unit) v
    if b < v.b then
      b := v.b
      ib := i
    if p < v.p then
      p := v.p
      ip := i
  unless (← h.read 1).isEmpty do throw (IO.userError "unexpected extra data")
  IO.println s!"ROWS {n+1} {b} {ib} {p} {ip}"

private def explain (m : String) (u : Vertex) (d : Jet) (v : Vertex) : String :=
  if m == "10000" then
    let p := TenGyr.upgrade d
    let x := (coded 607 p.x).get
    let details := s!"{showVertex v} joins={Ten.meet p u v} edges={TenGyr.edges p x}"
    s!"{details} state={TenGyr.state p x} transport={TenGyr.transport p}"
  else
    let isTen := m == "10"
    let x := (coded 543 d.x).get
    let edge := if isTen then Ten.edges d x else Giga.edges d x
    let state := if isTen then Ten.state d x else Giga.state d x
    let frame := if isTen then Ten.transport d else Giga.transport d
    s!"{showVertex v} joins={Ten.meet d u v} edges={edge} state={state} transport={frame}"

private def piece (r : Rules) (m : String) (rev : Bool) (lo n : Nat) (path : String) : IO Unit := do
  let h ← IO.FS.Handle.mk path .read
  let left ← read h 0
  let right ← read h 1
  unless (← h.read 1).isEmpty do throw (IO.userError "expected exactly two rows")
  let target := observe right
  let mut x := left
  let mut u := observe x
  verifyVertex r rev lo u
  verifyVertex r rev (lo+n) target
  let mut retries := 0
  for i in [:n] do
    let trial := if m == "10" then Ten.trial else Giga.trial
    let (a,t) := trial x false
    match r.accept u ⟨a,t,0⟩ with
    | some v =>
      x := t
      u := v
    | none =>
      retries := retries + 1
      let (d,y) := trial x true
      match r.accept u ⟨d,y,0⟩ with
      | some v =>
        x := y
        u := v
      | none =>
        let first := explain m u a (observe t)
        let retry := explain m u d (observe y)
        throw (IO.userError s!"step failed at tick {lo+i}\ntrial {first}\nretry {retry}")
  unless decide (x = right) || ((lo+n)%10000 == 0 && r.nearby u target) do
    throw (IO.userError s!"terminal comparison failed at tick {lo+n}")
  IO.println s!"PIECE {lo} {lo+n} {retries}"

def run (args : List String) : IO Unit := do
  let [kind,m,side,a,b,path] := args | throw (IO.userError "use diagnose.py")
  let r ← rules m
  let some i := a.toNat? | throw (IO.userError "expected a row count or tick")
  let some n := b.toNat? | throw (IO.userError "expected integer quarter years")
  let rev := side == "B"
  unless rev || side == "F" do throw (IO.userError "invalid time direction")
  unless n > 0 && 10000%n == 0 do throw (IO.userError "invalid unit size")
  if kind == "rows" then
    scan r rev i n path
  else if kind == "piece" && i%n == 0 then
    piece r m rev i n path
  else
    throw (IO.userError "expected rows or an aligned piece")

end SJSUCheckpoints

def main (args : List String) : IO Unit := SJSUCheckpoints.run args
