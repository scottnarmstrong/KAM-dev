/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Canonical
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Solar acceleration, action and reaction, and the canonical momentum equation. -/
public section
noncomputable section
namespace SJSUAnalysis.Canonical
open Edge
variable {d : ℕ} {l μ : ℝ} {ν c : Fin 3 → ℝ}

@[expose] def star (q : Configuration d) (i : Fin 3) := (len (q i)^3)⁻¹ • q i
@[expose] def interactions (ν : Fin 3 → ℝ) (q : Configuration d) (i : Fin 3) :=
  ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
    (ν j / len (q j - q i)^3) • (q j - q i)
@[expose] def momentumRate (μ : ℝ) (ν : Fin 3 → ℝ) (q : Configuration d) (i : Fin 3) :=
  -(ν i) • star q i + (μ*ν i) • interactions ν q i

private theorem antisymmetric {g : Fin 3 → Fin 3 → Vec d} (h : ∀ i j, g i j = -g j i) :
    ∑ i, ∑ j, g i j = 0 := by
  apply self_eq_neg.mp
  calc
    _ = ∑ i, ∑ j, -g j i :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ h _ _
    _ = _ := by simp only [Finset.sum_neg_distrib]; rw [Finset.sum_comm]

theorem pair_zero (κ : ℝ) (c : Fin 3 → ℝ) (q : Configuration d) :
    ∑ i, c i • ∑ j ∈ Finset.univ.erase i, c j • gravity κ (q i-q j) = 0 := by
  have he (i : Fin 3) :
      ∑ j ∈ Finset.univ.erase i, c j • gravity κ (q i-q j) =
        ∑ j, c j • gravity κ (q i-q j) :=
    by rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]; simp [gravity]
  simp only [he,Finset.smul_sum]
  apply antisymmetric
  intro i j
  change c i • c j • ((κ/len (q i-q j)^3) • (q i-q j)) =
    -(c j • c i • ((κ/len (q j-q i)^3) • (q j-q i)))
  rw [← neg_sub (q i) (q j), len_neg, smul_neg,smul_neg,smul_neg,neg_neg,smul_comm (c i)]

namespace Scaling
variable (h : Scaling l μ ν c)
include h

theorem acceleration (κ : ℝ) (q : Configuration d) :
    reflex c (newton κ c q) = -(∑ i, c i • gravity κ (q i)) := by
  let g := ∑ i, c i • gravity κ (q i)
  have he : weighted c (newton κ c q) = (1+∑ i, c i) • (-g) := by
    unfold weighted newton
    simp only [smul_sub, smul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      pair_zero κ c q, sub_zero,← Finset.sum_smul]
    change -g - (∑ i, c i) • g = _
    module
  rw [reflex,he,smul_smul,one_div_mul_cancel h.total.ne',one_smul]

theorem planet (q : Configuration d) (i : Fin 3) :
    ∑ j ∈ Finset.univ.erase i, c j • gravity (l^2) (q i-q j) =
      -(μ*l^2) • interactions ν q i := by
  have eq : Finset.univ.erase i = Finset.univ.filter (fun j ↦ j ≠ i) := by
    ext j; simp
  rw [eq,interactions,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change c j • ((l^2/len (q i-q j)^3) • (q i-q j)) = _
  rw [← neg_sub (q j) (q i), len_neg, smul_neg,smul_neg, ← neg_smul,smul_smul,smul_smul,
    h.masses j]
  congr 1
  ring

theorem momentum_acceleration (q : Configuration d) (i : Fin 3) :
    (1/l) • momentum l ν c (newton (l^2) c q) i = momentumRate μ ν q i := by
  have hp := h.time
  rw [momentum,h.acceleration,newton,h.planet q i]
  let g := ∑ j, c j • gravity (l^2) (q j)
  change (1/l) • (ν i/l) •
    (-gravity (l^2) (q i) - g - -(μ*l^2) • interactions ν q i - -g) = _
  have hs : gravity (l^2) (q i) = l^2 • star q i := by
    rw [star,smul_smul,← div_eq_mul_inv]
    rfl
  rw [hs,momentumRate]
  ext k
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.neg_apply,Pi.add_apply,smul_eq_mul]
  field_simp
  ring

end Scaling
end SJSUAnalysis.Canonical
end
