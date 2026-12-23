/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Result
public import SS9.Varying
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A conditional ten-million-year design

The numerical inequalities used here are closed propositions. The orbit
theorem requires every local test, including primitive bounds, on a complete
mesh of the stated length. No such ten-million-year mesh has been supplied.
-/

@[expose] public section
noncomputable section
namespace SS9
open Set Data

/-- A constant rate produces affine upper bounds on all the vertex radii. -/
theorem Mesh.Checked.varying_of_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Mesh E} {A : E → E} {J : E → E → E} {p : Budget} {N : ℕ} {a ε D : ℝ}
    (c : m.Checked A J p N) (hp : p.Admissible)
    (mean : ∀ i < N, (m.arc i).Mean A J (m.width i) ε D)
    (pos : 0 ≤ p.meanRate ε D) (charge : a + m.time N * p.meanRate ε D ≤ p.R) :
    m.Varying A J (fun _ ↦ p) (fun i ↦ m.node (i+1))
      (fun i ↦ a + m.time i * p.meanRate ε D) (fun _ ↦ 1) (fun _ ↦ p.meanRate ε D) N := by
  refine ⟨c.positive, c.start, c.checks, fun _ _ ↦ hp,
    fun _ _ ↦ Vertex.Change.same _, fun _ _ ↦ pos,
    fun i hi ↦ Or.inr ⟨ε,D,mean i hi,le_rfl⟩, ?_, ?_⟩
  · intro i hi
    have q := mul_le_mul_of_nonneg_right (c.mono hi le_rfl) pos
    dsimp only [Mesh.width]
    linarith only [q,charge]
  · intro i _
    dsimp only [Mesh.width]
    exact le_of_eq (by ring)

/-- Upper bounds for frames and pointwise errors used in the design. -/
def longBudget : Budget := ⟨4,2000000000,3/10^37,5/10^16,8/10^23⟩

theorem long_admissible : longBudget.Admissible := by
  constructor <;> norm_num [longBudget, Budget.reach, stateUnit]

theorem long_rate_nonneg : 0 ≤ longBudget.meanRate (8/10^42) (6/10^19) := by
  norm_num [longBudget, Budget.meanRate, Budget.reach, Budget.joinError, stateUnit, matrixUnit]

theorem long_budget :
    longBudget.C * (5/10^33 + stateUnit) +
      (32*10000000) * longBudget.meanRate (8/10^42) (6/10^19) ≤ longBudget.R := by
  norm_num [longBudget, Budget.meanRate, Budget.reach, Budget.joinError, stateUnit, matrixUnit]

/-- Sufficient local tests in normalized units for a physical-time conclusion.
The pointwise residuals belong to the checks in valid. The two stronger
primitive estimates are the additional hypotheses in mean. -/
theorem ten_million_of_mesh {m : Mesh (Configuration 3)} {N : ℕ}
    (valid : m.Checked (newton kappa masses) (newtonJac kappa masses) longBudget N)
    (mean : ∀ i < N, (m.arc i).Mean (newton kappa masses) (newtonJac kappa masses)
      (m.width i) (8/10^42) (6/10^19))
    (start : (m.node 0).center = stored)
    (finish : m.time N = 32*10000000)
    (dist : ∀ i < N, ∀ t ∈ Icc 0 (m.width i), Distances ((m.arc i).state t).1)
    (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 5/10^33) :
    ∃ x, x 0 = x₀ ∧ Follows acceleration x 0 10000000 ∧
      (∀ y, y 0 = x₀ → Follows acceleration y 0 10000000 →
        EqOn x y (Icc 0 10000000)) ∧
      (∀ t ∈ Icc 0 10000000, Separated (x t).1) ∧
      ∀ i < N, ∀ t ∈ Icc 0 (m.width i),
        ‖(x ((m.time i + t)/32)).1 - ((m.arc i).state t).1‖ ≤ longBudget.reach := by
  have box' : ‖scale (1/32) x₀ - epoch‖ ≤ 5/10^33 := by
    have r := (scale_shrinks x₀ initial).trans box
    rw [show scale (1/32) initial = epoch by simp [scale,initial,smul_smul]] at r
    exact r
  have close : ‖epoch - (m.node 0).center‖ ≤ stateUnit := start.symm ▸ rounding
  have charge : longBudget.C * (5/10^33 + stateUnit) +
      m.time N * longBudget.meanRate (8/10^42) (6/10^19) ≤ longBudget.R := by
    rw [finish]
    exact long_budget
  have change := valid.varying_of_mean long_admissible mean long_rate_nonneg charge
  obtain ⟨z,hz,dz,unique,away,_,tube⟩ :=
    continued_orbit parameters change dist (by rw [valid.start,zero_mul,add_zero]) close box'
  refine ⟨rescale 32 z,?_,dz.rescale (by norm_num) finish.symm,?_,?_,?_⟩
  · simp only [rescale,mul_zero,hz,scale_inverse]
  · intro y hy dy
    unfold acceleration at dy
    have s := dy.rescale (r := 1/32) (U := 32*10000000) (by norm_num) (by ring)
    rw [show (1/32)^2 * (32^2 * kappa) = kappa by ring, ← finish] at s
    have eq := unique _ (by simp only [rescale,mul_zero,hy]) s
    intro t ht
    have ht' : 32*t ∈ Icc 0 (m.time N) := by
      rw [finish]
      exact ⟨mul_nonneg (by norm_num) ht.1, mul_le_mul_of_nonneg_left ht.2 (by norm_num)⟩
    rw [rescale, eq ht', rescale, show 1/32 * (32*t) = t by ring,scale_inverse]
  · intro t ht
    apply away
    rw [finish]
    exact ⟨mul_nonneg (by norm_num) ht.1, mul_le_mul_of_nonneg_left ht.2 (by norm_num)⟩
  · intro i hi t ht
    rw [rescale,show 32 * ((m.time i + t) / 32) = m.time i + t by ring]
    exact tube i hi t ht

end SS9
end
end
