/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Tabulated
public import EnergyMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Energy and distance margins in the recorded numerical ranges

The scalar extrema bound a set of possible radii and speeds. The
production node test succeeds throughout an enlargement of that set.
Whether the true trajectory or a particular generator belongs to that
set is a separate question.
-/
@[expose] public section
namespace SS9L.Buffered
open SS9 SS9.Bands SS9L.EnergyMargin SS9L.AxisRead
open Recorded (Table stack read lower upper changes)

def clearance (k : Nat) (a b : Rat) : Prop :=
  if k < 45 then ((low k:Rat)+5000)^2 < a*10^12 ∧
                    b*10^12 < ((high k:Rat)-5000)^2
  else 985/1000 ≤ a ∧ b ≤ 1015/1000

instance (k : Nat) (a b : Rat) : Decidable (clearance k a b) := by
  unfold clearance
  split <;> infer_instance

def room (r : Nat → Nat) (k : Nat) : Prop := clearance k (lower r k) (upper r k)

instance (r : Nat → Nat) (k : Nat) : Decidable (room r k) := by
  unfold room
  infer_instance

structure Assessment (a : Table) (t n c : Nat) : Prop extends Recorded.Summary a t n c where
  margins : ∀ i < n, ∀ k < 54, room (a i) k

def check (x : ByteArray) (t n c : Nat) : Bool :=
  Recorded.check x t n c &&
    every (fun i ↦ every (fun k ↦ decide (room (read x i) k)) 54) n

variable {a b : Table} {s : ByteArray} {t m n c d : Nat}

theorem correct (ok : check s t n c = true) : Assessment (read s) t n c := by
  obtain ⟨h,g⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨Recorded.correct h,fun i hi k hk ↦ of_decide_eq_true (every_at (every_at g i hi) k hk)⟩

theorem Assessment.join (l : Assessment a t m c) (r : Assessment b (t+m) n d) :
    Assessment (stack a b m) t (m+n) (c+d) := by
  refine ⟨l.toSummary.join r.toSummary,?_⟩
  intro i hi k hk
  by_cases small : i < m
  · simpa only [stack,ite_eq_left small] using l.margins i small k hk
  · simp only [stack,ite_eq_right small]
    exact r.margins (i-m) (by omega) k hk

noncomputable section

def inside (w : Nat → Nat) (k : Nat) (x : ℝ) : Prop :=
  (lower w k:ℝ) ≤ x ∧ x ≤ (upper w k:ℝ)

theorem Assessment.gap (h : Assessment a t n c) (i k : Nat) (hi : i < n) (hk : k < 45)
    (r : ℝ) (hr : 0 ≤ r) (s : inside (a i) k (r^2)) :
    (low k:ℝ)/10^6 + 1/200 < r ∧ r < (high k:ℝ)/10^6 - 1/200 := by
  have H := h.margins i hi k (by omega)
  simp only [room,clearance,ite_eq_left hk] at H
  have l := (Rat.cast_lt (K := ℝ)).mpr H.1
  have u := (Rat.cast_lt (K := ℝ)).mpr H.2
  push_cast at l u
  have p : 5000 < high k := by
    have test : every (fun j ↦ decide (5000 < high j)) 45 = true := by decide +kernel
    exact of_decide_eq_true (every_at test k hk)
  have P : 5000 < (high k:ℝ) := by exact_mod_cast p
  constructor
  · apply lt_of_pow_lt_pow_left₀ (n := 2) hr
    linarith only [s.1,l]
  · apply lt_of_pow_lt_pow_left₀ (n := 2) (by linarith only [P])
    linarith only [s.2,u]

theorem Assessment.axis (h : Assessment a t n c) (i k : Nat) (hi : i < n) (hk : k < 9) :
    985/1000 ≤ lower (a i) (45+k) ∧ upper (a i) (45+k) ≤ 1015/1000 := by
  have L : ¬45+k < 45 := by omega
  simpa only [room,clearance,ite_eq_right L] using h.margins i hi (45+k) (by omega)

/-- A node whose radii and scaled speeds lie near values in the recorded
ranges of a single 25-year block. No pair of values is required to have
occurred together in the numerical integration. -/
def fits (w : Nat → Nat) (v : Wide.Node) : Prop :=
  ∀ k < 9, ∃ r u : ℝ, 0 ≤ r ∧ 0 ≤ u ∧ inside w k (r^2) ∧
    inside w (45+k) (ratio r u (mass k:ℝ) (scaleAU k)) ∧
    |lengthAt v k 0 - r| ≤ tol ∧ |lengthAt v k 1 - u| ≤ tol

theorem Assessment.accept (h : Assessment a t n c)
    (i : Nat) (hi : i < n) (v : Wide.Node) (hv : fits (a i) v) :
    AxisRead.test v = true := by
  apply test_of_region
  intro k hk
  obtain ⟨r,u,pr,pu,hr,hE,x,y⟩ := hv k hk
  have R := h.gap i k hi (by omega) r pr hr
  have H := h.axis i k hi hk
  have l := (Rat.cast_le (K := ℝ)).mpr H.1
  have f := (Rat.cast_le (K := ℝ)).mpr H.2
  push_cast at l f
  obtain ⟨gl,gh,vp,vm,vr,lo,up⟩ := specifications k hk
  refine ⟨r,u,⟨pu,?_,?_,gl,gh,vp,vm,?_,l.trans hE.1,hE.2.trans f⟩,x,y⟩
  · linarith only [R.1,lo]
  · linarith only [R.2,up]
  · linarith only [R.1,vr]

theorem Assessment.moved (h : Assessment a t n c) (i k : Nat) (hi : i < n) (hk : k < 45)
    (r x : ℝ) (hr : 0 ≤ r) (s : inside (a i) k (r^2)) (move : |x - r| ≤ 1/200) :
    (low k:ℝ)/10^6 < x ∧ x < (high k:ℝ)/10^6 := by
  obtain ⟨l,u⟩ := h.gap i k hi hk r hr s
  constructor <;> linarith only [l,u,(abs_le.mp move).1,(abs_le.mp move).2]

end
end SS9L.Buffered
end
