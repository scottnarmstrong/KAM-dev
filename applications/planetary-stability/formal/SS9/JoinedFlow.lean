/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.FutureOrbit
public import SS9.JoinTransport
public import SS9.TenBody
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Error accrued before a change of basis and continuation beyond it
-/
@[expose] public section
noncomputable section
namespace SS9
open Set Data

/-- Summing the increments controls the *difference* of the two error
vectors in their respective frames. No existence argument is needed here. -/
theorem Mesh.Checked.accumulated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Mesh E} {A : E → E} {J : E → E → E} {p : Budget} {N : ℕ} {a ε D : ℝ}
    {x : ℝ → E × E}
    (c : m.Checked A J p N) (hp : p.Admissible)
    (smooth : ∀ i < N, (m.arc i).Regular A J (m.width i))
    (mean : ∀ i < N, (m.arc i).Mean A J (m.width i) ε D)
    (pos : 0 ≤ p.meanRate ε D) (charge : a + m.time N * p.meanRate ε D ≤ p.R)
    (init : ‖(m.node 0).coeff (x 0)‖ ≤ a) (ode : Follows A x 0 (m.time N)) :
    ‖(m.node N).coeff (x (m.time N)) - (m.node 0).coeff (x 0)‖ ≤ m.time N * p.meanRate ε D := by
  have v := (c.varying_of_mean hp mean pos charge).tracking
  suffices h : ∀ j ≤ N, ‖(m.node j).coeff (x (m.time j)) - (m.node 0).coeff (x 0)‖ ≤
      m.time j * p.meanRate ε D from h N le_rfl
  intro j hj
  induction j with
  | zero => simp [c.start]
  | succ i ih =>
    have small : ‖(m.node i).coeff (x (m.time i))‖ ≤ a + m.time i * p.meanRate ε D := by
      rw [add_comm]
      exact (norm_le_norm_sub_add _ ((m.node 0).coeff (x 0))).trans
        (add_le_add (ih (Nat.le_of_succ_le hj)) init)
    have inc := v.increment smooth hj (ode.restrict (c.mono hj le_rfl)) small
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((m.node i).coeff (x (m.time i))) _).trans
      ((add_le_add inc (ih (Nat.le_of_succ_le hj))).trans
        (by unfold Mesh.width; rw [sub_mul,sub_add_cancel]))

/-- Two unique solutions on adjacent intervals give a unique solution
on the whole interval. The second piece starts its clock at zero. -/
theorem joined {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → E} {a b : ℝ} {x₀ : E × E} {x y : ℝ → E × E}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (init : x 0 = x₀) (dx : Follows A x 0 a)
    (ux : ∀ v, v 0 = x₀ → Follows A v 0 a → EqOn x v (Icc 0 a))
    (next : y 0 = x a) (dy : Follows A y 0 b)
    (uy : ∀ v, v 0 = x a → Follows A v 0 b → EqOn y v (Icc 0 b)) :
    ∃ z, z 0 = x₀ ∧ Follows A z 0 (a+b) ∧
      (∀ v, v 0 = x₀ → Follows A v 0 (a+b) → EqOn z v (Icc 0 (a+b))) ∧
      EqOn z x (Icc 0 a) ∧ EqOn z (fun t ↦ y (t-a)) (Icc a (a+b)) := by
  have tr := (show Solves (field A) (x a) b y from ⟨next,dy⟩).translate a
  have eq : x a = y (a-a) := by rw [sub_self,next]
  refine ⟨glue a x (fun t ↦ y (t-a)),(glue_left _ _ _ ha).trans init,
    dx.glue tr ha (le_add_of_nonneg_right hb) eq,?_,fun _ ht ↦ glue_left _ _ _ ht.2,
    fun _ ht ↦ glue_right (y := fun t ↦ y (t-a)) eq ht.1⟩
  intro v hv dv
  have first := ux v hv (dv.restrict (le_add_of_nonneg_right hb))
  have second := dv.last ha
  have agree : (fun s ↦ v (a+s)) 0 = x a := by
    rw [second.1]
    exact (first ⟨ha,le_rfl⟩).symm
  intro t ht
  rcases le_total t a with h | h
  · exact (glue_left _ _ _ h).trans (first ⟨ht.1,h⟩)
  · have right := uy _ agree second.2 (show t-a ∈ Icc 0 b from
        ⟨sub_nonneg.mpr h, sub_le_iff_le_add'.mpr ht.2⟩)
    rw [glue_right (y := fun t ↦ y (t-a)) eq h]
    simpa only [add_sub_cancel] using right

/-- Units and inertial coordinates for the joined normalized orbit. -/
theorem joined_inertial {x : ℝ → State 3} {x₀ : State 3} {t T : ℝ} (finish : t = 32*T)
    (ini : x 0 = scale (1/32) x₀) (ode : Follows (newton kappa masses) x 0 t)
    (uniq : ∀ y, y 0 = scale (1/32) x₀ → Follows (newton kappa masses) y 0 t →
      EqOn x y (Icc 0 t)) (safe : ∀ s ∈ Icc 0 t, Separated (x s).1) :
    Barycentric.Inertial (32^2*kappa) masses x₀ T := by
  have time (s : ℝ) (hs : s ∈ Icc 0 T) : 32*s ∈ Icc 0 t := by
    rw [finish]
    exact ⟨mul_nonneg (by norm_num) hs.1, mul_le_mul_of_nonneg_left hs.2 (by norm_num)⟩
  apply Barycentric.reconstruct parameters.mass (x := rescale 32 x) _
    (ode.rescale (by norm_num) finish.symm)
  · intro y hy dy
    have d := dy.rescale (r := 1/32) (U := 32*T) (by norm_num) (by ring)
    rw [show (1/32)^2 * (32^2 * kappa) = kappa by ring, ← finish] at d
    have eq := uniq _ (by simp only [rescale,mul_zero,hy]) d
    intro s hs
    rw [rescale,eq (time s hs),rescale,show 1/32 * (32*s) = s by ring,scale_inverse]
  · exact fun s hs ↦ safe _ (time s hs)
  · simp only [rescale,mul_zero,ini,scale_inverse]

end SS9
end
end
