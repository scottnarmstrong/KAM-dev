/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.IntervalProof
public import SJSUFull.Replay.NodeProof

/-!
The joint Boolean test implies the entire numerical premise. In particular
all step indices and all vertices are covered. This is a soundness theorem.
No evidence that the full computation terminated is assumed here.
-/

public section
namespace SJSUReplay
open PlanarSummary

structure Across (a : Series) (k : Nat) (rs : List Row) : Prop where
  cover : SJSUPacked.Covered a.trace.frameCap a.trace.inverseCap 4000000 k rs
  nodes : ∀ i, k < i → i ≤ 4000000 → (a.node i).Good
  steps : ∀ i, k ≤ i → i < 4000000 →
    SJSUPacked.EitherStep (a.jet i).data (a.node i).read (a.node (i+1)).read

theorem blocks_pass {a : Series} {k : Nat} {rs : List Row} (h : blocks a k rs = true) :
    Across a k rs := by
  induction rs generalizing k with
  | nil =>
    rw [blocks,decide_eq_true_eq] at h
    exact ⟨by rw [SJSUPacked.Covered]; exact h,by intros; omega,by intros; omega⟩
  | cons r rs ih =>
    rw [blocks,Bool.and_eq_true,List.all_eq_true] at h
    have tail := ih h.2
    have each (j : Nat) (hj : j < 10000) := h.1 j (List.mem_range.mpr hj)
    simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at each
    constructor
    · rw [SJSUPacked.Covered]
      exact ⟨fun i hi => (each i hi).1.1,tail.cover⟩
    · intro i hk hi
      by_cases endBlock : k+10000 < i
      · exact tail.nodes i endBlock hi
      obtain ⟨j,rfl⟩ : ∃ j, i = k+j+1 := ⟨i-k-1,by omega⟩
      exact vertex_pass (each j (by omega)).1.2
    intro i hk hi
    by_cases after : k+10000 ≤ i
    · exact tail.steps i after hi
    obtain ⟨j,rfl⟩ : ∃ j, i = k+j := ⟨i-k,by omega⟩
    exact interval_pass (each j (by omega)).2

theorem verify_pass {a : Series} {rs : List Row} {s : Summary} {z : Point}
    (h : verify a rs s z = true) : SJSUPacked.TraceTests a.trace rs s z := by
  rw [verify,Bool.and_eq_true] at h
  have p := blocks_pass h.2
  have h₀ := h.1
  simp only [starts,Bool.and_eq_true,decide_eq_true_eq] at h₀
  have nodes (i : Nat) (hi : i ≤ 4000000) : (a.node i).Good := by
    cases i with
    | zero => exact vertex_pass h₀.1.1
    | succ i => exact p.nodes _ (Nat.zero_lt_succ i) hi
  refine ⟨?_,fun i hi => (nodes i hi).frame,fun i hi => (nodes i hi).inverse,
    h₀.1.2,p.cover,fun i hi => (nodes i hi).check,fun i hi => (nodes i hi).obs,
    fun i hi => p.steps i (Nat.zero_le i) hi⟩
  funext i
  exact of_decide_eq_true (all12_true h₀.2 i)

/-- The only additional condition needed by the planar million-year theorem. -/
theorem sound {a b : Series} (h : passes a b = true) : SJSUPacked.FullTest := by
  rw [passes,Bool.and_eq_true] at h
  exact ⟨a.trace,b.trace,verify_pass h.1,verify_pass h.2⟩

end SJSUReplay
