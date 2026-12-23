/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Residual
public import SS9.Matrix
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The 54 column estimates imply the variational bound for arbitrary coefficients. -/
@[expose] public section
noncomputable section
namespace SS9.Coeff
open SS9.Edge Set

theorem jac_smul (m : ℝ) (x v : Vec 3) (r : ℝ) :
    jac m x (r • v) = r • jac m x v := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul,jac_row,jac_row,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.smul_apply,smul_eq_mul]
  ring

theorem newton_smul (m : ℝ) (c : Fin 9 → ℝ) (q u : Configuration 3) (r : ℝ) :
    newtonJac m c q (r • u) = r • newtonJac m c q u := by
  funext i
  simp only [newtonJac,assemble,Pi.smul_apply,← smul_sub,jac_smul]
  simp only [smul_sub,smul_neg,Finset.smul_sum,smul_smul,mul_comm r]

def linearization (m : ℝ) (c : Fin 9 → ℝ) (q : Configuration 3) :
    Configuration 3 →ₗ[ℝ] Configuration 3 where
  toFun := newtonJac m c q
  map_add' u v := by
    have H := newton_jac_sub m c q (u+v) v
    rw [add_sub_cancel_right] at H
    exact sub_eq_iff_eq_add.mp H
  map_smul' r u := newton_smul m c q u r

theorem linear_combine (m : ℝ) (c : Fin 9 → ℝ) (q : Configuration 3)
    (u : Label 3 → Configuration 3) (w : State 3) :
    newtonJac m c q (combine u w) = combine (fun k ↦ newtonJac m c q (u k)) w := by
  change linearization m c q (combine u w) = _
  rw [combine,map_sum]
  simp only [map_smul]
  rfl

theorem ResidualTest.variation_bound {s : Segment} {h m : ℚ} {c : Ratios} {l : Limits} {p : Budget}
    (r : ResidualTest s h m c l) (hm : 0 < m) (mass : MassBound (ratios c))
    (v : l.Valid p) {t : ℝ} (ht : t ∈ Icc 0 (h:ℝ)) (w : State 3) :
    ‖newtonJac m (ratios c) ((stepPath s.q s.y).state t).1
      ((stepPath s.q s.y).basis t w).1 - (stepPath s.q s.y).second t w‖ ≤ p.D*‖w‖ := by
  change ‖newtonJac m (ratios c) (read s.q t) (combine (fun i ↦ arc (s.y i) t) w).1 -
    combine (fun i ↦ read (second (s.y i)) t) w‖ ≤ _
  rw [combine_fst,linear_combine,combined_sub]
  have z := combined_bound (r.tangent_error ht hm mass v) w
  norm_num only [Nat.cast_ofNat,show (18:ℝ)*3=54 by norm_num] at z
  exact z.trans (mul_le_mul_of_nonneg_right v.variation (norm_nonneg w))

end SS9.Coeff
end
end
