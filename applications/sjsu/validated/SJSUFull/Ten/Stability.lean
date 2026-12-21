/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Ten.Orbit

/-!
Glue the two time directions at the specified epoch. The full phase
point used for the backward computation has its velocities reversed.
The bounds on the orbital elements hold at every real time.
-/
public section
noncomputable section
namespace SJSUReplay.Ten
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.Orbital SJSUPacked

theorem stability {a b : Series} {n : Nat} {x₀ : Phase}
    (p : Ready a false n) (q : Ready b true n)
    (hp : 0 < n) (hn : n ≤ ticks) (hx : ‖x₀-PlanarModel.center‖ ≤ 1/10^25) :
    Stable (l^2) c x₀ (-(years n)) (years n) bands := by
  have u := p.forward hp hn (p.inside (by
    rw [show SJSUReplay.initial false = Epoch.beginning.z from epoch_eq,Epoch.initialState]
    exact SJSUAnalysis.PlanarModel.initial) hx)
  have hy : ‖flip x₀ - flip PlanarModel.center‖ ≤ 1/10^25 := by rw [flip_dist]; exact hx
  have v := q.forward hp hn (q.inside (by
    rw [initial_eq,reverse_read,Epoch.initialState,flip_dist]
    exact SJSUAnalysis.PlanarModel.initial) hy)
  exact stable (Restarted.both (a := a) (b := b) u v) hp PlanarModel.solar.physical
    (PlanarModel.solar.sufficient SJSULong.Observed.marginsFit) finalAllowed
    (p.readings.nodes (by decide) PlanarModel.solar.physical SJSULong.Observed.fits)
    (q.readings.nodes (by decide) PlanarModel.solar.physical SJSULong.Observed.fits)

end SJSUReplay.Ten
end
