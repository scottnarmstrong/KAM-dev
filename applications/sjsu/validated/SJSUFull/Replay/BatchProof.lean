/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Batch
public import SJSUFull.Replay.Sound

/-! Reconstruction of one trace from independently checked byte records. -/

public section
namespace SJSUReplay.Wire
open PlanarSummary

variable {a : Batch} {i k : Nat}

theorem right_node (hi : i < 10000) :
    (joined a).node (10000*k+i+1) = (a k).node (i+1) := by
  simp only [joined,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
  rw [show (10000*k+i)/10000 = k by omega,show (10000*k+i)%10000 = i by omega]

theorem left_node (h : connected a k = true) (hi : i < 10000) :
    (joined a).node (10000*k+i) = (a k).node i := by
  cases i with
  | succ i =>
    rw [← Nat.add_assoc]
    exact right_node (by omega)
  | zero =>
    rw [connected,decide_eq_true_eq] at h
    rcases h with h|h
    · subst k
      rfl
    by_cases hk : k = 0
    · subst k
      rfl
    simp only [joined,ite_eq_right (show 10000*k+0 ≠ 0 by omega)]
    rw [show (10000*k+0-1)/10000 = k-1 by omega,
      show (10000*k+0-1)%10000+1 = 10000 by omega, Block.node, h, Block.node]

theorem jet_at (hi : i < 10000) : (joined a).jet (10000*k+i) = (a k).jet i := by
  simp only [joined]
  rw [show (10000*k+i)/10000 = k by omega,show (10000*k+i)%10000 = i by omega]

theorem check_join {rs : List Row} (h : checks a k rs = true) :
    blocks (joined a) (10000*k) rs = true := by
  induction rs generalizing k with
  | nil =>
    rw [blocks]
    exact h
  | cons r rs ih =>
    rw [checks,Bool.and_eq_true,Bool.and_eq_true,Block.check,List.all_eq_true] at h
    rw [blocks,Bool.and_eq_true,List.all_eq_true]
    refine ⟨?_,?_⟩
    · intro i hi
      have h₀ := List.mem_range.mp hi
      rw [left_node h.1.1 h₀,jet_at h₀,right_node h₀]
      exact h.1.2 i hi
    rw [← Nat.mul_succ]
    exact ih h.2

theorem batch_pass {rows : List Row} {s : Summary} {z : Point}
    (h : batchCheck a rows s z = true) :
    verify (joined a) rows s z = true := by
  rw [batchCheck,Bool.and_eq_true] at h
  rw [verify,Bool.and_eq_true]
  exact ⟨h.1,check_join h.2⟩

theorem soundBlocks {a b : Batch} (h : bothDirections a b = true) :
    SJSUPacked.FullTest := by
  rw [bothDirections,Bool.and_eq_true] at h
  apply sound (a := joined a) (b := joined b)
  rw [passes,Bool.and_eq_true]
  exact ⟨batch_pass h.1,batch_pass h.2⟩

end SJSUReplay.Wire
