/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Scaled.Path
public import SJSUFull.Rational.RationalJoin
import Mathlib.Tactic.NormNum

/-!
The shared state uses physical velocity in both schemes. Halving the time
variable changes the argument and multiplies the derivative by one half.
It makes no change to the required distance at the common endpoint.
-/

public section
noncomputable section
namespace SJSUScaled
open Polynomial SJSURational

variable {d : ℕ} {u v : ℚ}

@[expose] def atShort (x : Orbit d) (r : ℚ) : Point d :=
  fun i => if i.1 = 0 then (x i.2.1 i.2.2).eval r else
    1/2*(speed x i.2.1 i.2.2).eval r

theorem at_orbit (x : Orbit d) (r : ℚ) : sample (orbit x) r = atShort x (r/2) := by
  funext i
  simp only [sample,orbit,line,speed,atShort,halve_d,eval_mul,eval_C,halve_eval]

structure Link (x : Orbit d) (p q : Point d) (u : ℚ) : Prop where
  start : p = atShort x 0
  stop : ∀ i, |atShort x (1/8) i - q i| ≤ 2*u

theorem Link.sound {x : Orbit d} {p q : Point d} (h : Link x p q u) :
    Meeting (orbit x) p q u := by
  constructor
  · rw [at_orbit,zero_div,h.start]
  intro i
  rw [at_orbit,show (1/4:ℚ)/2 = 1/8 by norm_num]
  exact h.stop i

structure Joins (b : Local d) (p q : Corner d) (u v : ℚ) : Prop where
  center : Link b.q p.z q.z u
  frame : ∀ i, Link (b.y i) (byColumn p.F i) (byColumn q.F i) v

theorem Joins.sound {b : Local d} {p q : Corner d} (h : Joins b p q u v) :
    JoinCheck (physical b) p q u v :=
  ⟨h.center.sound,fun j => (h.frame j).sound⟩

end SJSUScaled
end
