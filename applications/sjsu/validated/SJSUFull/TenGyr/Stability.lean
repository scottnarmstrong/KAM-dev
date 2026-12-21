/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.TenGyr.Orbit

/-!
Glue the two time directions at the specified epoch. The full phase
point used for the backward computation has its velocities reversed.
The bounds on the orbital elements hold at every real time.
-/
public section
noncomputable section
namespace SJSUReplay.TenGyr
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.Orbital SJSUPacked

open SJSUReplay.Giga (Plan)
variable {plan : Plan} {C r ρ : ℝ} (g : Fits plan C r ρ)
include g

theorem Fits.stability {a b : Series} {n : Nat} {x₀ : Phase}
    (p : Ready plan a false n) (q : Ready plan b true n)
    (hp : 0 < n) (hn : n ≤ plan.ticks) (hx : ‖x₀-PlanarModel.center‖ ≤ ρ) :
    Stable (l^2) c x₀ (-(years n)) (years n) bands := by
  have u := p.forward g hp hn (p.inside g (by
    rw [show SJSUReplay.initial false = Epoch.beginning.z from epoch_eq,Epoch.initialState]
    exact SJSUAnalysis.PlanarModel.initial) hx)
  have hy : ‖flip x₀ - flip PlanarModel.center‖ ≤ ρ := by rw [flip_dist]; exact hx
  have v := q.forward g hp hn (q.inside g (by
    rw [initial_eq,reverse_read,Epoch.initialState,flip_dist]
    exact SJSUAnalysis.PlanarModel.initial) hy)
  exact stable (Restarted.both (a := a) (b := b) u v) hp PlanarModel.solar.physical
    (PlanarModel.solar.sufficient SJSULong.Observed.marginsFit) finalAllowed
    (p.readings.nodes (by decide) PlanarModel.solar.physical SJSULong.Observed.fits)
    (q.readings.nodes (by decide) PlanarModel.solar.physical SJSULong.Observed.fits)

end SJSUReplay.TenGyr
end
