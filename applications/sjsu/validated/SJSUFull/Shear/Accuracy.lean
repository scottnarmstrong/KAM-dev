/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shear.Dynamics
public import SJSUFull.Shear.Step
public import SJSUFull.Shear.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Derive the local change of the scaling columns from the ordinary
polynomial tests, the center comparison and the uniform precision bounds.
-/

public section
noncomputable section
namespace SJSUShear
open SJSUAnalysis Set Finset

variable {T i d : ℕ} {κ s ε D U V : ℝ} {c : Fin 3 → ℝ}
variable {v : ℕ → Vertex (Configuration d)} {j : ℕ → Jet (Configuration d)}
variable {B C r : ℕ → ℝ} {x : ℝ → State d} {P : Projection d}

theorem segment (reg : Regime d κ c 1)
    (hx : Follows (newton κ c) x 0 (SJSUAnalysis.years (4*T)))
    (hd : ∀ t ∈ Set.Icc 0 (SJSUAnalysis.years (4*T)), Distances (x t).1)
    (hi : i < 4*T) (a : ℝ) :
    Linear (newton κ c) (fun u ↦ x (SJSUAnalysis.years i + u))
      (fun u ↦ tangent κ c x a (SJSUAnalysis.years i + u))
      (fun u ↦ jac κ c (x (SJSUAnalysis.years i + u)).1) := by
  have maps : MapsTo (fun u ↦ SJSUAnalysis.years i + u) window
      (Set.Icc 0 (SJSUAnalysis.years (4*T))) := by
    intro t ht
    refine ⟨add_nonneg (years_nonneg _) ht.1,?_⟩
    exact (add_le_add_right ht.2 _).trans ((years_succ i).symm.le.trans (years_mono hi))
  constructor
  · intro t ht
    have hh := (variation hx (maps ht) (derivative reg (hd _ (maps ht))) a).scomp t
      ((hasDerivAt_id' t).const_add (SJSUAnalysis.years i)).hasDerivWithinAt maps
    rw [one_smul] at hh
    exact hh
  · exact fun _ ht z ↦ reg.operator (hd _ (maps ht)) z
  · exact fun _ ht ↦ derivative reg (hd _ (maps ht))

theorem error (chain : Chain (newton κ c) (4*T) v j B C r ε D 1 U V)
    (caps : Caps B C T) (hs : Scale T s) (prec : Precision s ε D U V)
    (reg : Regime d κ c 1) (inv : Inverse P v C T)
    (hx : Follows (newton κ c) x 0 (SJSUAnalysis.years (4*T)))
    (init : ‖x 0 - (v 0).center‖ ≤ U)
    (hd : ∀ t ∈ Set.Icc 0 (SJSUAnalysis.years (4*T)), Distances (x t).1)
    (hi : i < 4*T) (k : ℕ) :
    ‖column κ c x P k (i+1) - column κ c x P k i‖ ≤ s/420 * ‖column κ c x P k i‖ := by
  let w := column κ c x P k i
  let y := tangent κ c x (time k)
  have link := chain.join i hi
  have h0 : y (SJSUAnalysis.years i + 0) = (j i).frame 0 w := by
    rw [add_zero,← link.initial]
    exact (inv.right i hi.le _).symm
  have h1 := (segment reg hx hd hi (time k)).compare (chain.check i hi)
    hs.allow.1 hs.allow.2 (caps.frame i hi.le) h0 (onStep chain caps hs prec hx init hi)
  have h2 := link.frame w
  have diff : ‖y (SJSUAnalysis.years (i+1)) - (v (i+1)).frame w‖ ≤
      (4*(D+48*allowance s)/15 + V) * ‖w‖ := by
    rw [years_succ,add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((j i).frame (1/4) w) _).trans
      (add_le_add h1 h2)
  have hm := chain.control _ hi
  have hp := hs.charge (caps.inverse _ hi) hm.C_nonneg prec
  have he : column κ c x P k (i+1) - w =
      P (i+1) (y (SJSUAnalysis.years (i+1)) - (v (i+1)).frame w) := by
    rw [map_sub,inv.left _ hi]
    rfl
  change ‖column κ c x P k (i+1) - w‖ ≤ s/420 * ‖w‖
  rw [he]
  refine ((P _).le_opNorm _).trans ?_
  have h3 := mul_le_mul (inv.cap _ hi) diff (norm_nonneg _) hm.C_nonneg
  exact h3.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hp (norm_nonneg _))

theorem accuracy (chain : Chain (newton κ c) (4*T) v j B C r ε D 1 U V)
    (caps : Caps B C T) (hs : Scale T s) (prec : Precision s ε D U V)
    (reg : Regime d κ c 1) (inv : Inverse P v C T)
    (hx : Follows (newton κ c) x 0 (SJSUAnalysis.years (4*T)))
    (init : ‖x 0 - (v 0).center‖ ≤ U)
    (hd : ∀ t ∈ Set.Icc 0 (SJSUAnalysis.years (4*T)), Distances (x t).1) :
    Accurate κ c x P (fun _ ↦ s/420) T := by
  refine ⟨?_,fun _ _ ↦ div_nonneg hs.pos.le (by norm_num),
    fun k _ _ hi ↦ error chain caps hs prec reg inv hx init hd hi k⟩
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  linarith [hs.unit]

end SJSUShear
end
