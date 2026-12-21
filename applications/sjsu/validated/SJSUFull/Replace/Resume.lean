/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replace.Block
public import SJSUFull.Columns.Block

/-!
Resume at an explicit vertex. The internal state of the coefficient generator
is arbitrary, including on the very first step. This makes the common vertex
independent of how either side stores or decodes its proposal data.
-/

public section
namespace SJSUReplace
open SJSUReplay

variable {α : Type}

@[expose] def attach (m : Method α) : Method (α × Vertex) where
  view a := a.2
  propose a := let p := m.propose a.1; (p.1,p.2,m.view p.2)

theorem attach_scan (m : Method α) (r : Array PlanarSummary.Row) (done : Vertex → Bool)
    (n i : Nat) (x : α) (u : Vertex) (h : n = 0 → u = m.view x) :
    (attach m).scan r (fun a => done a.2) n i (x,u) u =
      m.scan r (fun a => done (m.view a)) n i x u := by
  induction n generalizing i x u with
  | zero => rw [Method.scan,Method.scan,h rfl]
  | succ n ih =>
    rw [Method.scan,Method.scan]
    change (accept (budget r i) u (m.propose x).1 (m.view (m.propose x).2) &&
      (attach m).scan r (fun a => done a.2) n (i+1)
        ((m.propose x).2,m.view (m.propose x).2) (m.view (m.propose x).2)) = _
    rw [ih _ _ _ (fun _ => rfl)]

variable {rev : Bool} {k : Nat} {u v : Vertex}

theorem fromScan {m : Method α} {x : α} (a : beginAt rev k u = true)
    (b : m.scan (limits rev).toArray (fun t => endAt rev k (m.view t) v)
      10000 (10000*k) x u = true) : Block rev k u v := by
  refine fromRun (m := attach m) (x := (x,u)) (y := (x,v)) (rev := rev) (k := k) ?_
  change (beginAt rev k u &&
    (attach m).scan (limits rev).toArray (fun t => endAt rev k t.2 v)
      10000 (10000*k) (x,u) u) = true
  rw [attach_scan _ _ (fun z => endAt rev k z v) _ _ _ _ (by intro e; omega),a,b]
  rfl

open SJSUTaylor

@[expose, noinline] def resume (rev : Bool) (k : Nat) (u : Vertex) (x : Tick) (v : Vertex) :=
  beginAt rev k u && SJSUColumns.scan (limits rev).toArray
    (fun t => endAt rev k (observe t) v) 10000 (10000*k) x u

theorem resume_pass {x : Tick} (h : resume rev k u x v = true) : Block rev k u v := by
  rw [resume,Bool.and_eq_true,SJSUColumns.scan_eq] at h
  exact fromScan (m := SJSUColumns.method) h.1 h.2

end SJSUReplace
