/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Family
public import SJSUFull.Shift.Relax
public import SJSUFull.Replay.RestartStable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A numerical proof with prescribed restarts permits many different choices
of epoch. The new initial positions and velocities can vary independently
in a small box about the true solution at the new epoch.
-/

public section
noncomputable section
namespace SJSUShift.Recorded
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarModel
open SJSUAnalysis.PlanarRecords
open SJSUReplay SJSUReplay.Restarted SJSUPacked
variable {T n : ℕ} {a b : Series} {rev : Bool} {z : State 2}

theorem one (p : Restarted a rev (4*T)) (ht : 4*T ≤ 4000000)
    (hn : 0 < n) (span : n ≤ 400000)
    (start : ‖z-readPoint (a.node 0).z 160‖ ≤ 1/2^160) :
    Patches (l^2) c z T n (2/10^22) bands := by
  have bound := p.measured ht
  have w := Sparse.relax (U := allowanceX) (V := allowanceF)
    (fun _ hi ↦ p.controlled hi) bound.Bmax bound.Cmax
    (fun _ hi ↦ p.check hi) (by norm_num [Sparse.D])
    (fun _ hi ↦ p.join hi) (fun _ ↦ le_rfl) Sparse.recorded_matrix
  have clear : Clear (4*T) (jet a) := by
    intro i hi t h
    obtain ⟨_,hb⟩ := (p.steps i hi).valid
    exact (hb.edges.distance planarAdmissible h).apart (by decide)
  exact Sparse.patches w ht hn span Sparse.planar clear start
    solar.physical (solar.sufficient adequate) finalAllowed
    (p.readingsAt.nodes (by decide) solar.physical bandsFit)

theorem both (p : Restarted a false (4*T)) (q : Restarted b true (4*T))
    (hT : 0 < T) (ht : 4*T ≤ 4000000) (hn : 0 < n) (span : n ≤ 400000) :
    Family T n (2/10^22) := by
  have h := Restarted.stability p q (by omega) ht (x₀ := center)
    (by rw [sub_self,norm_zero]; norm_num)
  rw [show years (4*T) = T by unfold years; push_cast; ring] at h
  apply from_windows hn
  apply windows h
  · apply one p ht hn span
    rw [p.entry,show SJSUReplay.initial false = Epoch.beginning.z from epoch_eq,
      Epoch.initialState]
    exact PlanarModel.initial
  · apply one q ht hn span
    rw [q.entry,initial_eq,reverse_read,Epoch.initialState,flip_dist]
    exact PlanarModel.initial

end SJSUShift.Recorded
end
