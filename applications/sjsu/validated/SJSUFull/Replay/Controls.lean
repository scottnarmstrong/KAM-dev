/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Charges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Certified controls on the frame and the accumulated error at each vertex. -/

public section
noncomputable section
namespace SJSUReplay.Restarted
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUPacked Method

@[expose] def B (a : Series) := bNorm a.trace.frameCap
@[expose] def C (a : Series) := cNorm a.trace.inverseCap
@[expose] def R (rev : Bool) := start (summary rev)
@[expose] def radius (a : Series) (rev : Bool) := majorant (charge (B a) (C a) (R rev)) (R rev)
@[expose] def value (a : Series) := seen a.trace
@[expose] def jet (a : Series) (i : Nat) := (SJSUPacked.path (a.jet i).data).jet (l^2) c

variable {a : Series} {n i : Nat} {rev : Bool} (h : Restarted a rev n)
include h

theorem node (hi : i ≤ n) : (a.node i).Good := by
  cases i with
  | zero =>
    have hh := h.first
    simp only [starts,Bool.and_eq_true] at hh
    exact vertex_pass hh.1.1
  | succ i => exact (h.steps i hi).next

theorem measured (hn : n ≤ 4000000) :
    Measurement (B a) (C a) n 12000000 (recordZ (summary rev).weighted) := by
  refine ⟨fun i _ => left_nonneg _ i,fun i _ => right_nonneg _ i,?_,?_,?_⟩
  · intro j hj
    rw [B,bNorm,div_le_iff₀ (by positivity)]
    change ((a.node j).b : ℝ) ≤ _
    exact_mod_cast (h.node hj).frame
  · intro j hj
    exact (monotoneC (h.node hj).inverse).trans (by norm_num [recordC])
  apply sum_of_cover _ hn
  apply cover_index
  · rw [limits_length]
  intro j _
  rw [Nat.zero_add]
  by_cases hj : j < n
  · rw [left,right,ite_eq_left hj,ite_eq_left (show j+1 ≤ n from hj)]
    exact ⟨(h.steps j hj).frame,(h.steps j hj).inverse⟩
  simp only [left,right,ite_eq_right hj,ite_eq_right (show ¬j+1 ≤ n from hj)]
  exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem controlled (hi : i ≤ n) : Controlled (value a i) (B a i) (C a i) := by
  have v := h.node hi
  have hp : (0 : ℝ) ≤ ((a.node i).p:ℝ)/2^32 := by positivity
  have hmax : ((a.node i).p:ℝ) ≤ 11000000*2^32 := by exact_mod_cast v.inverse
  have ht := weightedTest hp (by linarith)
  have he : C a i = 1001/1000*(((a.node i).p:ℝ)/2^32) := by
    rw [C,cNorm,recordC,mul_div_assoc]
    rfl
  rw [he]
  exact (v.check.rounded (u := (a.node i).read)).controlled ht
    (by positivity) (mul_nonneg (by norm_num) hp)

theorem scalar (hn : n ≤ 4000000) (hi : i < n) :
    radius a rev i + delta (B a i) (C a (i+1)) (2/10^32) (2/10^16) 1
      (allowanceX i) (allowanceF i) (radius a rev i) ≤ radius a rev (i+1) := by
  have m := h.measured hn
  have p := costs hn rev
  have u : 0 ≤ allowanceX i := add_nonneg p.U0 (fee_nonneg i (by norm_num))
  have v : 0 ≤ allowanceF i := add_nonneg p.V0 (fee_nonneg i (by norm_num))
  exact (accumulation hn m).advance hi (g := fun r => charge (B a) (C a) r i) le_rfl
    (fun _ hs => delta_scale (m.B0 i hi.le) (m.C0 _ hi)
      p.ε0 p.D0 p.Q0 u v p.Rpos.le hs)

theorem bound (hn : n ≤ 4000000) (hi : i ≤ n) :
    B a i * radius a rev i ≤ 1/10^12 := by
  have m := h.measured hn
  have inc := accumulation hn m
  have p := costs hn rev
  apply le_trans _ p.small
  exact mul_le_mul (m.Bmax _ hi) (inc.cap hi)
    (mul_nonneg (div_nonneg p.Rpos.le (inc.pos hi).le) p.Rpos.le) (by norm_num)

theorem inside (hn : n ≤ 4000000) {z x₀ : Phase}
    (hi : ‖z-readPoint (a.node 0).z 160‖ ≤ 1/2^160) (hx : ‖x₀-z‖ ≤ 1/10^21) :
    Inside (value a 0) x₀ (radius a rev 0) := by
  have m := h.measured hn
  rw [radius,R,(accumulation hn m).initial]
  apply (h.controlled (Nat.zero_le _)).start
  have hh := h.first
  simp only [starts,Bool.and_eq_true,decide_eq_true_eq] at hh
  have he := (norm_sub_le_norm_sub_add_norm_sub x₀ z (value a 0).center).trans (add_le_add hx hi)
  exact (mul_le_mul_of_nonneg_left he (m.C0 0 (Nat.zero_le _))).trans
    (mul_le_mul_of_nonneg_right (monotoneC hh.1.2) (by positivity))

theorem entry : (a.node 0).z = initial rev := by
  have hh := h.first
  simp only [starts,Bool.and_eq_true] at hh
  funext j
  exact of_decide_eq_true (all12_true hh.2 j)

end SJSUReplay.Restarted
end
