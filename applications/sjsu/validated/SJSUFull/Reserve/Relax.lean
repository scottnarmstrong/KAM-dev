/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Reserve.Plan
public import SJSUFull.Feed.Join

/-!
A previously checked segment can be retained if the inverse limit is raised.
All other inequalities, exact endpoints, the starting test, the orientation
and the absolute indices stay the same.
-/
public section
namespace SJSUReplay.Giga
open SJSUReplay

theorem vertex_of_le {p q : Plan} (hp : p.peak ≤ q.peak) {v : Vertex}
    (h : vertex p v = true) : vertex q v = true := by
  simp only [vertex,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨⟨⟨h.1.1.1,Nat.le_trans h.1.1.2 (Nat.mul_le_mul_right _ hp)⟩,h.1.2⟩,h.2⟩

end SJSUReplay.Giga

namespace SJSUFeed
open SJSUTaylor SJSUReplay

variable {p q : Giga.Plan} {i j : Nat} {s t : Tick} {rev : Bool}

theorem long_weaken (hp : p.peak ≤ q.peak) (h : (long p).Segment rev i j s t) :
    (long q).Segment rev i j s t := by
  obtain ⟨origin,hi,x,hx,hy,f⟩ := h
  refine ⟨origin,hi,x,hx,hy,?_⟩
  intro k a b
  have g := f k a b
  exact ⟨Giga.vertex_of_le hp g.left,Giga.vertex_of_le hp g.right,g.localTest⟩

/-- Used at a join with a mixture of original and relaxed segments. -/
theorem asReserve (h : (long p).Segment rev i j s t) (hp : p.peak ≤ Giga.reserve.peak) :
    (long Giga.reserve).Segment rev i j s t :=
  long_weaken hp h

theorem reserve_of_billion (h : (long Giga.billion).Segment rev i j s t) :
    (long Giga.reserve).Segment rev i j s t :=
  long_weaken (by decide) h

end SJSUFeed
