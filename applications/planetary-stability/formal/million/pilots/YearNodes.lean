/-
Copyright (c) 2026. All rights reserved.
-/
module
public import YearTable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing each integer checkpoint with twelve annual coordinates

The bound on the velocity is in units of 32 AU per year. The year
test uses only the difference of the squared radii and its physical
time derivative. Here a componentwise coordinate check suffices to
supply both observations, including the error of the true orbit.
-/
@[expose] public section
namespace SS9L.Census
open SS9 SS9.Bands SS9.Edge SS9.Wide SS9L.Two
open Recorded (value)
open SS9.Coeff (readPoint)

abbrev Row := ℕ → ℕ

def matching (r : Row) (b : Node) (i f j : ℕ) : Bool :=
  every (fun a ↦
    let x := value (r (j+a))
    decide (-64 ≤ x ∧ x ≤ 64 ∧
      -(1/10^9) ≤ AxisRead.component b i f a - x ∧
      AxisRead.component b i f a - x ≤ 1/10^9)) 3

def fits (r : Row) (b : Node) : Bool :=
  matching r b 7 0 1 && matching r b 8 0 4 && matching r b 7 1 7 && matching r b 8 1 10

def inner (r : Row) (i j : ℕ) : Rat :=
  value (r i)*value (r j) + value (r (i+1))*value (r (j+1)) +
    value (r (i+2))*value (r (j+2))

noncomputable section

structure Small (x y : ℝ) : Prop where
  length : |y| ≤ 64
  error : |x - y| ≤ 2/10^9

theorem product {x y u v : ℝ} (p : Small x u) (q : Small y v) :
    |x*y-u*v| ≤ 258/10^9 := by
  have B : |y| ≤ 65 := by
    have d := abs_le.mp q.error
    exact abs_le.mpr ⟨by linarith only [d.1,(abs_le.mp q.length).1],
      by linarith only [d.2,(abs_le.mp q.length).2]⟩
  rw [show x*y-u*v=(x-u)*y + u*(y-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul p.error B (abs_nonneg _) (by norm_num))
      (mul_le_mul p.length q.error (abs_nonneg _) (by norm_num))).trans (by norm_num)

variable {r : Row} {b : Node} {i j : ℕ} {x y : Vec 3}

def Close (r : Row) (i : ℕ) (x : Vec 3) : Prop :=
  ∀ a : Fin 3, Small (x a) (value (r (i+a.val)))

theorem dot_close (p : Close r i x) (q : Close r j y) :
    |dot x y - (inner r i j:ℝ)| ≤ 774/10^9 := by
  let d (a : Fin 3) := x a*y a - (value (r (i+a.val)):ℝ)*value (r (j+a.val))
  have g (a : Fin 3) : |d a| ≤ 258/10^9 := product (p a) (q a)
  have e : dot x y - (inner r i j:ℝ) = d 0 + d 1 + d 2 := by
    simp only [inner,d,dot,Fin.sum_univ_three,
      Fin.val_zero,Fin.val_one,show (2:Fin 3).val=2 by rfl,Nat.add_zero,
      Rat.cast_add,Rat.cast_mul]
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add (g 0) (g 1))) (g 2)).trans (by norm_num)

theorem at_component {p : ℝ} {a : Fin 3} {k : Fin 9} {f : Fin 2}
    (pass : matching r b k.val f.val i = true)
    (bound : |p - (b.point (f,k,a):ℝ)| ≤ 5/10^18) :
    Small p (value (r (i+a.val))) := by
  obtain ⟨l,u,g,h⟩ := of_decide_eq_true (every_at pass a.val a.isLt)
  rw [AxisRead.read_eq] at g h
  have s := Rat.cast_le (K := ℝ) |>.mpr g
  have t := Rat.cast_le (K := ℝ) |>.mpr h
  push_cast at s t
  exact ⟨abs_le.mpr ⟨by exact_mod_cast l,by exact_mod_cast u⟩,
    abs_le.mpr ⟨by linarith only [s,(abs_le.mp bound).1],
      by linarith only [t,(abs_le.mp bound).2]⟩⟩

theorem match_moment {u : ℝ → State 3} {t : ℝ}
    (pass : fits r b = true) (shadow : ‖scale (1/32) (u t) - readPoint b.point‖ ≤ 5/10^18) :
    Matches (observation r) (radial u t) (radialSpeed u t) := by
  simp only [fits,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨p,q⟩,s⟩,h⟩ := pass
  have P {k : Fin 9} {i : ℕ} (ok : matching r b k.val 0 i = true) :
      Close r i ((u t).1 k) := by
    intro a
    apply at_component (f := 0) (k := k) ok
    exact (norm_le_pi_norm _ a).trans ((norm_le_pi_norm _ k).trans ((fst_le _).trans shadow))
  have V {k : Fin 9} {i : ℕ} (ok : matching r b k.val 1 i = true) :
      Close r i ((scale (1/32) (u t)).2 k) := by
    intro a
    apply at_component (f := 1) (k := k) ok
    exact (norm_le_pi_norm _ a).trans ((norm_le_pi_norm _ k).trans ((snd_le _).trans shadow))
  have change (k : Fin 9) :
      speed k (u t) = 64 * dot ((u t).1 k) ((scale (1/32) (u t)).2 k) := by
    simp [speed,dot,scale,Fin.sum_univ_succ]
    ring
  have a := dot_close (P (k := 8) q) (P (k := 8) q)
  have d := dot_close (P (k := 7) p) (P (k := 7) p)
  have e := dot_close (P (k := 8) q) (V (k := 8) h)
  have j := dot_close (P (k := 7) p) (V (k := 7) s)
  have eps : (slack:ℝ) = 1/10000 := by norm_num [slack]
  constructor
  · change |sqLen _ - sqLen _ - ((inner r 4 4 - inner r 1 1 : Rat):ℝ)| ≤ _
    rw [Rat.cast_sub,eps]
    simp only [sqLen,pow_two]
    unfold dot at a d
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp a).1,(abs_le.mp d).2],
      by linarith only [(abs_le.mp a).2,(abs_le.mp d).1]⟩
  · change |speed _ _ - speed _ _ - ((64*(inner r 4 10-inner r 1 7) : Rat):ℝ)| ≤ _
    rw [change,change,Rat.cast_mul,Rat.cast_sub,eps]
    push_cast
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp e).1,(abs_le.mp j).2],
      by linarith only [(abs_le.mp e).2,(abs_le.mp j).1]⟩
end
end SS9L.Census
end
