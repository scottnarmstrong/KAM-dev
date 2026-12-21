/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Fast.Small

/-! The two vertex tests agree for every input, including a rejected one. -/

public section
namespace SJSUFast
open SJSUReplay

theorem all_iff {f : Slot → Bool} : all12 f = true ↔ ∀ i, f i = true := by
  refine ⟨all12_true,fun h => ?_⟩
  simp only [all12,all2,all3,h,Bool.and_self]

theorem vertex_eq (x : Vertex) : vertex x = nodeTest x := by
  apply Bool.eq_iff_iff.mpr
  simp only [vertex,nodeTest,invertible,inverseTest,Bool.and_eq_true,all_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨b,p⟩,q⟩,obs⟩
    refine ⟨⟨⟨b,p⟩,fun i => ?_⟩,obs⟩
    rw [score_eq x i (smallRow x b p (fun j => (q j).1) (fun j => (q j).2.1) i)]
    exact q i
  · rintro ⟨⟨⟨b,p⟩,q⟩,obs⟩
    refine ⟨⟨⟨b,p⟩,fun i => ?_⟩,obs⟩
    rw [← score_eq x i (smallRow x b p (fun j => (q j).1) (fun j => (q j).2.1) i)]
    exact q i

end SJSUFast
