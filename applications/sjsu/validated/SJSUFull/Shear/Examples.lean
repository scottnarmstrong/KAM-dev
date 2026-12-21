/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shear.Ceiling
public import SJSUFull.Analysis.Models
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Numerical consequences for the uniform join tolerances of the three
linear schemes. Bounds on the motion remain hypotheses here.
-/

public section
noncomputable section
namespace SJSUShear
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarModel

theorem precisionMillion :
    Precision (1000000:ℝ)⁻¹ (2/10^32) (2/10^16) (2/2^160) (24/2^96) := by
  constructor <;> constructor <;> norm_num

theorem precisionTen :
    Precision (10000000:ℝ)⁻¹ (2/10^36) (2/10^18) (2/2^160) (24/2^96) := by
  constructor <;> constructor <;> norm_num

theorem precisionBillion :
    Precision (1000000000:ℝ)⁻¹ (2/10^44) (2/10^22) (2/2^224) (24/2^104) := by
  constructor <;> constructor <;> norm_num

variable {x : ℝ → State 2} {ρ : ℝ}
variable {v : ℕ → Vertex (Configuration 2)} {j : ℕ → Jet (Configuration 2)}
variable {B C r : ℕ → ℝ}

theorem mass (i : Fin 3) : c i ≤ 1/1000 :=
  (solar.masses i).2.trans (mass_max i)

theorem linearMillion (motion : Motion (l^2) c x 0 1000000)
    (bands : InBands (l^2) c x 0 1000000)
    (chain : Chain (newton (l^2) c) 4000000 v j B C r
      (2/10^32) (2/10^16) 1 (2/2^160) (24/2^96))
    (caps : Caps B C 1000000) (init : ‖x 0 - (v 0).center‖ ≤ 1/2^160)
    (hp : 0 ≤ ρ) (input : ρ * C 0 ≤ r 0) : ρ < 4/10^16 := by
  have prec := precisionMillion
  have h := ceiling (by decide : 2000 ≤ 1000000) motion bands mass chain caps
    (by simpa only [Nat.cast_ofNat] using prec) (by linarith) hp input
  norm_num at h ⊢
  linarith

theorem linearTen (motion : Motion (l^2) c x 0 10000000)
    (bands : InBands (l^2) c x 0 10000000)
    (chain : Chain (newton (l^2) c) 40000000 v j B C r
      (2/10^36) (2/10^18) 1 (2/2^160) (24/2^96))
    (caps : Caps B C 10000000) (init : ‖x 0 - (v 0).center‖ ≤ 1/2^160)
    (hp : 0 ≤ ρ) (input : ρ * C 0 ≤ r 0) : ρ < 4/10^19 := by
  have prec := precisionTen
  have h := ceiling (by decide : 2000 ≤ 10000000) motion bands mass chain caps
    (by simpa only [Nat.cast_ofNat] using prec) (by linarith) hp input
  norm_num at h ⊢
  linarith

theorem linearBillion (motion : Motion (l^2) c x 0 1000000000)
    (bands : InBands (l^2) c x 0 1000000000)
    (chain : Chain (newton (l^2) c) 4000000000 v j B C r
      (2/10^44) (2/10^22) 1 (2/2^224) (24/2^104))
    (caps : Caps B C 1000000000) (init : ‖x 0 - (v 0).center‖ ≤ 1/2^224)
    (hp : 0 ≤ ρ) (input : ρ * C 0 ≤ r 0) : ρ < 4/10^25 := by
  have prec := precisionBillion
  have h := ceiling (by decide : 2000 ≤ 1000000000) motion bands mass chain caps
    (by simpa only [Nat.cast_ofNat] using prec) (by linarith) hp input
  norm_num at h ⊢
  linarith

end SJSUShear
end
