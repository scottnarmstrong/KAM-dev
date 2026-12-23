/-
Copyright (c) 2026. All rights reserved.
-/
module
public import TwoChanges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Signs at selected endpoints of a continuous Newtonian orbit

Take an arbitrary prefix of an accepted local path. Uniqueness and
the endpoint error estimate recover the radial order for that same
orbit. The proof uses the precise integer node on the path.
-/
@[expose] public section
noncomputable section
namespace SS9L.Two
open SS9 SS9.Bands SS9.Edge SS9.Data SS9.Million SS9.ExtendedAxis SS9.Coeff
open SS9.Wide (Node)
open SS9L.Size Set

variable {i j n : ℕ} {a b : Node} {T e : ℝ} {x₀ : State 3} {u : ℝ → State 3}

theorem endpoint (h : Part i j n a b) (cap : j-i ≤ 19200000)
    (box : ‖x₀ - localInitial a‖ ≤ 1/10^32)
    (init : u 0 = x₀) (ode : Follows acceleration u 0 T)
    (time : (↑(j-i):ℝ)/128 = e) (endle : e ≤ T) :
    ‖scale (1/32) (u e) - readPoint b.point‖ < 5/10^18 := by
  obtain ⟨r,q,_⟩ := (h.path Bulk.correct).tape
  have finish : q.mesh.time n = 32 * e := by
    rw [q.end_time,Nat.cast_mul,Nat.cast_ofNat,← time]
    ring
  have endtime : q.mesh.time n ≤ 32*150000 := by
    have H := Nat.cast_le (α := ℝ) |>.mpr cap
    push_cast at H
    linarith only [finish,time,H]
  have pay : budget.C * (1/10^32 + stateUnit) + q.mesh.time n * budget.rate ≤ budget.R :=
    (add_le_add_right (mul_le_mul_of_nonneg_right endtime
      (Budget.rate_nonneg admissible)) _).trans cost
  have center : ‖readPoint a.point - (q.mesh.node 0).center‖ ≤ stateUnit := by
    rw [q.center_at (Nat.zero_le _),q.first]
    norm_num [stateUnit]
  have entry : ‖scale (1/32) x₀ - readPoint a.point‖ ≤ 1/10^32 := by
    have H := (scale_shrinks x₀ _).trans box
    rw [show scale (1/32) (localInitial a) = readPoint a.point by
      simp [localInitial,scale,smul_smul]] at H
    exact H
  obtain ⟨x,_,_,unique,_,nodes,_⟩ :=
    confined_orbit parameters q.leg.checked q.leg.clear admissible pay center entry
  have d := (ode.restrict endle).rescale (r := 1/32) (U := q.mesh.time n) (by norm_num)
    (by rw [finish];ring)
  change Follows (newton ((1/32)^2 * (32^2*kappa)) masses) _ _ _ at d
  rw [show (1/32)^2 * (32^2 * kappa) = kappa by ring] at d
  have eq := unique _ (by simp only [rescale,mul_zero,init]) d
    (show q.mesh.time n ∈ Icc 0 (q.mesh.time n) from ⟨q.leg.checked.nonneg le_rfl,le_rfl⟩)
  have tail := nodes n le_rfl
  rw [eq,rescale,finish,show 1/32*(32*e) = e by ring,q.center_at le_rfl,q.last] at tail
  exact tail.trans_lt (by norm_num [budget])

def diff (b : Node) : Rat := AxisRead.square b 8 0 - AxisRead.square b 7 0

def sign (b : Node) (pos : Bool) : Bool :=
  if pos then decide (1/100000 < diff b) else decide (diff b < -(1/100000))

theorem error {v : State 3} (safe : InBands v.1)
    (near : ‖scale (1/32) v - readPoint b.point‖ < 5/10^18) :
    |(sqLen (v.1 8) - sqLen (v.1 7)) - (diff b:ℝ)| ≤ 2/10^14 := by
  have at_i (k : Fin 9) :
      |sqLen (v.1 k) - (AxisRead.square b k 0:ℝ)| ≤ 1/10^14 := by
    have H := (norm_le_pi_norm _ k).trans_lt ((fst_le _).trans_lt near)
    change ‖v.1 k - (readPoint b.point).1 k‖ < _ at H
    have G := AxisRead.square_eq b k (0:Fin 2)
    change AxisRead.square b k 0 = sumSq b.point 0 k at G
    rw [G,read_zero]
    exact close_squares (fun l ↦ (coord_length (v.1 k) l).trans ((SS9L.bounds safe).1 k).2.le) H
  have g : |sqLen (v.1 8) - (AxisRead.square b 8 0:ℝ)| ≤ 1/10^14 := at_i 8
  have f : |sqLen (v.1 7) - (AxisRead.square b 7 0:ℝ)| ≤ 1/10^14 := at_i 7
  rw [diff,Rat.cast_sub]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp g).1,(abs_le.mp f).2],
    by linarith only [(abs_le.mp g).2,(abs_le.mp f).1]⟩

theorem order (h : Part i j n a b) (cap : j-i ≤ 19200000)
    (box : ‖x₀ - localInitial a‖ ≤ 1/10^32) (init : u 0 = x₀)
    (ode : Follows acceleration u 0 T) (safe : ∀ t ∈ Icc 0 T, InBands (u t).1)
    (time : (↑(j-i):ℝ)/128 = e) (endle : e ≤ T)
    {pos : Bool} (flag : sign b pos = true) :
    if pos then 0 < radial u e else radial u e < 0 := by
  have le : 0 ≤ e := by rw [← time]; positivity
  have H := error (safe e ⟨le,endle⟩) (endpoint h cap box init ode time endle)
  change |radial u e - (diff b:ℝ)| ≤ 2/10^14 at H
  cases pos <;> simp only [sign,ite_false,ite_true,decide_eq_true_eq,Bool.false_eq_true] at flag ⊢
  · have a := (Rat.cast_lt (K := ℝ)).mpr flag
    push_cast at a
    linarith only [a,(abs_le.mp H).2]
  · have a := (Rat.cast_lt (K := ℝ)).mpr flag
    push_cast at a
    linarith only [a,(abs_le.mp H).1]

end SS9L.Two
end
end
