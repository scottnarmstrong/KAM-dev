/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.RestartResult

/-!
The proposed polynomials can come from different procedures on adjacent blocks.
The observation map, the acceptance tests and the checkpoint at every shared
endpoint stay the same. In particular a block need never be recalculated merely
because the procedure used on subsequent blocks has changed.
-/

public section
noncomputable section
namespace SJSUFlex
open SJSUReplay

abbrev Rule (α : Type) := α → Jet × α

variable {α : Type} {v : α → Vertex}

@[expose] def tagged (v : α → Vertex) : Method (Rule α × α) where
  view a := v a.2
  propose a := let p := a.1 a.2; (p.1,a.1,p.2)

theorem scan (f : Rule α) (r : Array PlanarSummary.Row) (done : α → Bool)
    (n i : Nat) (x : α) (u : Vertex) :
    (tagged v).scan r (fun a => done a.2) n i (f,x) u =
      (Method.mk v f).scan r done n i x u := by
  induction n generalizing i x u with
  | zero => rfl
  | succ n ih =>
    rw [Method.scan,Method.scan]
    change (accept (budget r i) u (f x).1 (v (f x).2) &&
      (tagged v).scan r (fun a => done a.2) n (i+1) (f,(f x).2) (v (f x).2)) = _
    rw [ih]

theorem block (f g : Rule α) (rev : Bool) (k : Nat) (x y : α) :
    (tagged v).block rev k (f,x) (g,y) =
      (Method.mk v f).block rev k x y := by
  let a := (limits rev).toArray
  let r := budget a (10000*k+9999)
  let done := fun t => settle r (v t) (v y)
  let ok := if 10000*k = 0 then starts (v x) (initial rev) (summary rev) else vertex (v x)
  exact congrArg (fun b => ok && b) (scan (v := v) f a done 10000 (10000*k) x (v x))

@[expose] def Checked (v : α → Vertex) (rev : Bool) (x : Nat → α) (lo hi : Nat) : Prop :=
  ∀ k, lo ≤ k → k < hi →
    ∃ f : Rule α, (Method.mk v f).block rev k (x k) (x (k+1)) = true

variable {rev : Bool} {x y : Nat → α} {i j k n : Nat}

theorem isolated {f : Rule α}
    (h : (Method.mk v f).block rev k (x k) (x (k+1)) = true) :
    Checked v rev x k (k+1) := by
  intro l hl hk
  exact ⟨f,by rwa [show l = k by omega]⟩

theorem Checked.append (h : Checked v rev x i j) (g : Checked v rev x j k) :
    Checked v rev x i k := by
  intro l hl hk
  by_cases hj : l < j
  · exact h l hl hj
  exact g l (by omega) hk

/-- Select a rule independently on each block. Its tag at the *end* of a
block plays no role in the terminal test. -/
theorem witnesses (hp : 0 < n) (h : Checked v rev x 0 n) :
    ∃ a : Nat → Rule α × α, ∀ k, k < n →
      (tagged v).block rev k (a k) (a (k+1)) = true := by
  let s := fun k (hk : k < n) => h k (Nat.zero_le k) hk
  let f := fun k => if hk : k < n then (s k hk).choose else (s 0 hp).choose
  refine ⟨fun k => (f k,x k),?_⟩
  intro k hk
  rw [block]
  have e : f k = (s k hk).choose := dite_eq_left hk
  rw [e]
  exact (s k hk).choose_spec

theorem assembled (hp : 0 < n) (h : Checked v false x 0 n) (g : Checked v true y 0 n) :
    ∃ p q, (tagged v).Accepted p q n := by
  obtain ⟨p,hp'⟩ := witnesses hp h
  obtain ⟨q,hq⟩ := witnesses hp g
  exact ⟨p,q,hp',hq⟩

end SJSUFlex
end
