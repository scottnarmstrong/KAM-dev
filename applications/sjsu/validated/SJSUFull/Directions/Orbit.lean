/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Directions.Entry
public import SJSUFull.Schedule.Bridge
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Preserve the initial frame when assembling blocks. The two directions
use different preimages of the same physical perturbation. Only the
velocity components change sign in the backward check.
-/

public section
noncomputable section
namespace SJSUDirections
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.PlanarBridge SJSUAnalysis.Orbital SJSUPacked
open SJSUTaylor SJSUReplay SJSUFlex

variable {a b : Series} {n : ℕ} {rev : Bool} {X W V : MatrixI}

theorem flip_three (x z d : Phase) :
    ‖flip x - flip z - flip d‖ = ‖x - z - d‖ := by
  rw [show flip x - flip z = flip (x-z) by
    ext <;> simp [SJSUAnalysis.flip,sub_eq_add_neg,add_comm],flip_dist]

theorem stability (p : Restarted a false n) (q : Restarted b true n) (hp : 0 < n)
    (hn : n ≤ 4000000) (f : check false X (a.node 0).f W = true)
    (g : check true X (b.node 0).f V = true) {x u : Phase}
    (hx : ‖x-center-readMap X 100 u‖ ≤ margin u) :
    Stable (l^2) c x (-(years n)) (years n) bands := by
  have pos := p.forward hp hn (entry p hn f (z := center) (x := x) (u := u) (by
    rw [p.entry,show initial false = Epoch.beginning.z from epoch_eq,Epoch.initialState]
    exact SJSUAnalysis.PlanarModel.initial) hx)
  have neg := q.forward hp hn (entry q hn g (z := flip center) (x := flip x) (u := u) (by
    rw [q.entry,initial_eq,reverse_read,Epoch.initialState,flip_dist]
    exact SJSUAnalysis.PlanarModel.initial) (by
      change ‖flip x - flip center - flip (readMap X 100 u)‖ ≤ margin u
      rw [flip_three]
      exact hx))
  exact stable (Restarted.both pos neg) hp PlanarModel.solar.physical
    (PlanarModel.solar.sufficient adequate) finalAllowed
    (p.readingsAt.nodes (by decide) PlanarModel.solar.physical bandsFit)
    (q.readingsAt.nodes (by decide) PlanarModel.solar.physical bandsFit)

theorem startingFrame {x : ℕ → Tick} (hp : 0 < n)
    (h : SJSUFlex.Checked observe rev x 0 n) :
    ∃ a : Series, Restarted a rev (10000*n) ∧ (a.node 0).f = matrix (x 0).f := by
  let s := fun k (hk : k < n) => h k (Nat.zero_le k) hk
  let f := fun k => if hk : k < n then (s k hk).choose else (s 0 hp).choose
  let t := fun k => (f k,x k)
  refine ⟨(tagged observe).restarted t,Method.of_blocks hp ?_,rfl⟩
  intro k hk
  dsimp only [t]
  rw [SJSUFlex.block]
  have e : f k = (s k hk).choose := dite_eq_left hk
  rw [e]
  exact (s k hk).choose_spec

open SJSUSchedule

/-- The extra checks involve only the two first frames. The original
block proofs, including all their joins, are unchanged. -/
theorem physical {plan : Plan} {x y : String} (h : passes plan n x y = true)
    (f : check false X (matrix (checkpoint x 0).f) W = true)
    (g : check true X (matrix (checkpoint y 0).f) V = true)
    {z : Canonical.Phase 2} {u : Phase}
    (hx : ‖Canonical.input l μ ν z-center-readMap X 100 u‖ ≤ margin u) :
    Method.Result (2500*n) z := by
  obtain ⟨hp,hn,pair⟩ := SJSUSchedule.both h
  obtain ⟨p,hp',ep⟩ := startingFrame hp pair.forward
  obtain ⟨q,hq',eq⟩ := startingFrame hp pair.backward
  rw [← ep] at f
  rw [← eq] at g
  have ht : 0 < years (10000*n) := by unfold years; positivity
  rw [show (2500 : ℝ)*n = years (10000*n) by norm_num [years]; ring]
  exact reconstruct scaling planarClearances (transfer scaling
    ((neg_lt_zero.mpr ht).trans ht) ⟨neg_nonpos.mpr ht.le,ht.le⟩
    (stability hp' hq' (by omega) (by omega) f g hx))

end SJSUDirections
end
