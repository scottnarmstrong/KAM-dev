/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Assembly
public import SJSUFull.Schedule.Confinement
public import SJSUFull.Links.Result

/-!
Consequences of arithmetic proofs. The number n counts quarter years
in each direction from the new initial condition. The number m counts
2,500-year blocks in each direction from the original epoch.
-/

public section
noncomputable section
namespace SJSUShift.Recorded
open SJSUReplay SJSUReplay.Method
variable {α : Type} {a : Method α} {x y : ℕ → α} {m n : ℕ}

theorem cover {u v a b : Vertex} (h : SJSULinks.Cover false 0 m u v)
    (g : SJSULinks.Cover true 0 m a b) (hm : m ≤ 400) (hn : 0 < n)
    (span : n ≤ 400000) : Family (2500*m) n (2/10^22) := by
  obtain ⟨_,_,p⟩ := SJSULinks.both h g
  obtain ⟨_,_,p⟩ := p.accepted h.positive
  exact accepted p h.positive hm hn span

theorem schedule (h : SJSUSchedule.Million.test m = true)
    (hn : 0 < n) (span : n ≤ 400000) :
    Family (2500*m) n (2/10^22) := by
  unfold SJSUSchedule.Million.test at h
  obtain ⟨hp,hm,p⟩ := SJSUSchedule.both h
  obtain ⟨_,_,ok⟩ := SJSUFlex.assembled hp p.forward p.backward
  exact accepted ok hp hm hn span

/-- All starts on the quarter-year grid from 100,000 through 900,000 years
in either direction, with another 100,000 years checked on either side. -/
theorem million (h : SJSUSchedule.Million.test 400 = true) :
    Family 1000000 400000 (2/10^22) :=
  schedule h (by decide) le_rfl

end SJSUShift.Recorded
end
