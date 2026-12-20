/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Flat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Equivalent algebraic formulas in the frozen osculating-element vocabulary. -/
public section
noncomputable section
namespace SJSUAnalysis.Canonical
open Edge Orbital
variable {d : ℕ} {l μ γ : ℝ} {ν c : Fin 3 → ℝ} {q v : Vec d}

theorem parameter_pos (h : Scaling l μ ν c) (i : Fin 3) : 0 < 1+μ*ν i :=
  add_pos zero_lt_one (mul_pos h.small (h.positive _))

theorem axis_osc (hg : 0 < γ) (hq : 0 < len q) (ha : 0 < alpha γ q v) :
    -γ/(2*(sqLen v/2 - γ/len q)) = axis γ q v := by
  have he : 2*(sqLen v/2-γ/len q) = -γ*alpha γ q v := by
    unfold alpha
    field_simp
    ring
  rw [he,axis]
  field_simp

theorem ecc_osc (hg : 0 < γ) (hq : 0 < len q) (v : Vec d) :
    (1/γ) • ((sqLen v-γ/len q) • q - dot q v • v) = eccVec γ q v := by
  ext i
  simp only [eccVec,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  field_simp

end SJSUAnalysis.Canonical
end
