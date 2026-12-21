/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Clear
public import SJSUFull.Shift.Glue
import Mathlib.Tactic.Linarith

/-! A two-sided initial value problem based at an interior vertex. -/

public section
noncomputable section
namespace SJSUShift
open Set SJSUAnalysis SJSUAnalysis.Orbital
variable {d T n k : ℕ} {ε D Q L r₀ κ : ℝ} {U V r r' : ℕ → ℝ} {c : Fin 3 → ℝ}
variable {v : ℕ → Vertex (Configuration d)} {j : ℕ → Jet (Configuration d)}
variable {y : State d} {box : Fin 3 → Band} {marg : Fin 3 → Margins}

structure Plans (n k : ℕ) (ε D Q L : ℝ) (U V r r' : ℕ → ℝ) (r₀ : ℝ) : Prop where
  right : Plan n ε D Q L (ahead U k) (ahead V k) r
  left : Plan n ε D Q L (behind U k) (behind V k) r'
  start : r₀ ≤ r 0
  jump : r₀ + factor L * (U (k-1) + V (k-1) * r₀) ≤ r' 0

theorem enclosed (h : Mesh (newton κ c) (4*T) v j ε D Q L U V)
    (b : Jumps L U V) (m : Plans n k ε D Q L U V r r' r₀)
    (hn : 0 < n) (clear : Clear (4*T) j)
    (a : Interior T n k) (hx : Inside (v k) y r₀) :
    Enclosed κ c y (years n) n (fun i ↦ v (k+i)) (fun i ↦ mirror (v (k-i))) := by
  apply glueDirections
  · have hp : Inside (v (k+0)) y (r 0) := by
      obtain ⟨w,hw,hh⟩ := hx
      exact ⟨w,hw.trans m.start,hh⟩
    exact cover hn (clear.right a) (h.forward a m.right) m.right hp
      (fun i _ ↦ by norm_num)
  · exact cover hn (clear.left a) (h.backward b a m.left) m.left
      (h.reverse_start b a hx m.jump) (fun i _ ↦ near_original h b a i)

theorem mirrored_nodes (a : Interior T n k)
    (h : AtVertices κ c box (4*T) v) :
    AtVertices κ c box n (fun i ↦ mirror (v (k-i))) := by
  intro i _ z hz
  have hh := h (k-i) ((Nat.sub_le _ _).trans a.center) (flip z)
  have he : ‖flip z - (v (k-i)).center‖ ≤ 1/10^12 := by
    rw [← SJSUAnalysis.flip_flip (v (k-i)).center,flip_dist]
    exact hz
  simpa only [SJSUAnalysis.flip_flip] using (hh he).flip

theorem stable_inside (h : Mesh (newton κ c) (4*T) v j ε D Q L U V)
    (b : Jumps L U V) (m : Plans n k ε D Q L U V r r' r₀)
    (hn : 0 < n) (clear : Clear (4*T) j)
    (a : Interior T n k) (hx : Inside (v k) y r₀)
    (hp : Physical κ c) (hm : Sufficient c marg) (hb : ∀ i, Allowed (results marg i))
    (hv : AtVertices κ c (nodes marg) (4*T) v) :
    Stable κ c y (-(years n)) (years n) (results marg) :=
  stable (enclosed h b m hn clear a hx) hn hp hm hb
    (fun _ hi ↦ hv _ (a.future hi)) (mirrored_nodes a hv)

end SJSUShift
end
