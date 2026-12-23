/-
Copyright (c) 2026. All rights reserved.
-/
module
public import TwoSamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An exact double change in the last year of a local path

The first clock is arbitrary. No assumption relates this local starting
point to an earlier initial condition. Each of the four observed signs
is attached to the endpoint of a prefix of the path.
-/
@[expose] public section
noncomputable section
namespace SS9L.Two
open SS9 SS9.Bands SS9.Edge SS9.Data SS9.Barycentric SS9.ExtendedAxis
open SS9.Wide (Node)
open SS9L.Size Set

def Episode (x₀ : State 3) (Y : ℕ) : Prop :=
  Detailed x₀ ((Y:ℝ)+1) ∧
  ∀ x : ℝ → Phase 9 3, x 0 = embed masses x₀ →
    Follows (absolute (32^2*kappa) masses) x 0 ((Y:ℝ)+1) →
    DoubleChange (fun t ↦ observe (x t)) Y

theorem episode {i y n m r s : ℕ} {a b c d e : Node}
    (l : Part i (i+128*y+49) n a b)
    (u : Part (i+128*y+49) (i+128*y+50) m b c)
    (v : Part (i+128*y+50) (i+128*y+127) r c d)
    (w : Part (i+128*y+127) (i+128*y+128) s d e)
    (cap : y < 150000)
    (p : sign b true = true) (q : sign c false = true)
    (f : sign d false = true) (g : sign e true = true)
    (x₀ : State 3) (box : ‖x₀ - localInitial a‖ ≤ 1/10^32) :
    Episode x₀ y := by
  have two := l.join u
  have three := two.join v
  have four := three.join w
  have check (k : ℕ) : (↑(i+128*y+k-i):ℝ)/128 = (y:ℝ)+(k:ℝ)/128 := by
    rw [show i+128*y+k-i = 128*y+k by omega]
    push_cast
    ring
  have last : (↑(i+128*y+128-i):ℝ)/128 = (y:ℝ)+1 := by rw [check];norm_num
  have all := four.local_start (by omega) x₀ box
  rw [last] at all
  refine ⟨all,?_⟩
  intro x ini ode
  obtain ⟨z,_,_,unique,safe⟩ := all
  let path := fun t ↦ observe (x t)
  have rel : Follows acceleration path 0 ((y:ℝ)+1) :=
    map_orbit (relativeMap 3) (relative_law _ _) ode
  have start : path 0 = x₀ := by simp only [path,ini,observe_embed]
  have ok (t : ℝ) (ht : t ∈ Icc 0 ((y:ℝ)+1)) :
      InBands (path t).1 ∧ Within (path t) := by
    dsimp only [path]
    rw [← unique x ini ode ht]
    exact (safe t ht).2.2.2
  have dist (t : ℝ) (ht : t ∈ Icc 0 ((y:ℝ)+1)) := (ok t ht).1
  have bend := curvature (Nat.cast_nonneg y) rel dist (fun t ht ↦ (ok t ht).2)
  apply twice bend
  · exact order l (by omega) box start rel dist
      (by rw [check];norm_num) (by linarith) p
  · exact order two (by omega) box start rel dist
      (by rw [check];norm_num) (by linarith) q
  · exact order three (by omega) box start rel dist
      (by rw [check];norm_num) (by linarith) f
  · exact order four (by omega) box start rel dist last le_rfl g

end SS9L.Two
end
end
