/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.Kernel.SegDefs

/-!
# LG00-CERT: the segment check with the segment's operations read once

The landed `ComposeCkpt.segPrefixOk` and `ComposeCkpt.segResultOk` read the operation of slot `i`
as `ops.getD i nopOp`, a walk of `i` steps through the whole program, once per operation of the
segment: for a segment near the end of a program of 7816 operations this is the dominant kernel
cost (a segment of 67 operations at slot 7749 used 7.1 GB in its prefix check alone). Here the
operations of slot `i ∈ [start, stop)` are read from the segment's own list `s.ops ops` (computed
once and shared), at `i - start`. `segOk_eq_fast` proves the landed `segOk` equal to `segOkFast`.
Computation-only: no landed definition changes.
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp

variable {α : Type} [CertArith α]

/-- `SegSpec.liveEff` with the operation read from the segment's list. -/
def liveFast (s : SegSpec) (ops : List SlpOp) (i : ℕ) : Bool :=
  s.live.contains i || ((s.ops ops).getD (i - s.start) nopOp).fallible

/-- `ComposeCkpt.segPrefixOk` with the operations read from the segment's list. -/
def segPrefixFast (C : ComposeCkpt α) (ops : List SlpOp) (j : ℕ) : Bool :=
  match C.segs[j]?, C.metas[j]?, C.metas[j + 1]? with
  | some s, some m, some _ =>
    decide (m.len = s.start) && decide (s.start ≤ s.stop) && decide (s.stop ≤ ops.length) &&
      (List.range' s.start (s.stop - s.start)).all fun i =>
        !liveFast s ops i || (opDeps ((s.ops ops).getD (i - s.start) nopOp)).all fun a =>
          decide (a < i) && (s.imports.contains a || (decide (s.start ≤ a) && liveFast s ops a))
  | _, _, _ => false

/-- `ComposeCkpt.segResultOk` with the operations read from the segment's list. -/
def segResultFast [DecidableEq α] (C : ComposeCkpt α) (W : CertWeight) (ops : List SlpOp) (j : ℕ)
    (st : ComposeState α) : Bool :=
  match C.segs[j]?, C.metas[j + 1]? with
  | some s, some m' =>
    st.stateMeta.segBeq m' && s.exports.all fun e =>
      decide (s.start ≤ e) && decide (e < s.stop) && liveFast s ops e &&
        match C.pairOpt e with
        | some p => pairBeq (st.slot W e) p
        | none => false
  | _, _ => false

/-- The landed `segOk` with the fast prefix and result checks. -/
def segOkFast [DecidableEq α] (C : ComposeCkpt α) (n : ℕ) (ops : List SlpOp)
    (K : CertEmbedding α) (wit : Witnesses α) (W : CertWeight) (cfg : ModelConfig α)
    (pe : PiEnclosure α) (j : ℕ) : Bool :=
  segPrefixFast C ops j &&
    match C.segs[j]?, C.metas[j]? with
    | some s, some m =>
      match shadowRun n K wit W cfg pe s (some (ComposeState.seed W m C s.imports)) (s.ops ops) with
      | some st => segResultFast C W ops j st
      | none => false
    | _, _ => false

/-! ### Equality with the landed checks -/

theorem getD_segOps {s : SegSpec} {ops : List SlpOp} {i : ℕ} (h₁ : s.start ≤ i) (h₂ : i < s.stop) :
    ops.getD i nopOp = (s.ops ops).getD (i - s.start) nopOp := by
  unfold SegSpec.ops
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
    List.getElem?_drop, Nat.add_sub_cancel' h₁]

theorem liveEff_eq_fast {s : SegSpec} {ops : List SlpOp} {i : ℕ} (h₁ : s.start ≤ i)
    (h₂ : i < s.stop) : s.liveEff ops i = liveFast s ops i := by
  unfold SegSpec.liveEff liveFast
  rw [getD_segOps h₁ h₂]

theorem all_congr_mem {β : Type} {l : List β} {f g : β → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  exact ⟨fun h' x hx => (h x hx) ▸ h' x hx, fun h' x hx => (h x hx).symm ▸ h' x hx⟩

omit [CertArith α] in
/-- The prefix check. -/
theorem segPrefixOk_eq_fast (C : ComposeCkpt α) (ops : List SlpOp) (j : ℕ) :
    C.segPrefixOk ops j = segPrefixFast C ops j := by
  unfold ComposeCkpt.segPrefixOk segPrefixFast
  cases C.segs[j]? with
  | none => rfl
  | some s =>
  cases C.metas[j]? with
  | none => rfl
  | some m =>
  cases C.metas[j + 1]? with
  | none => rfl
  | some m' =>
  dsimp only
  congr 1
  refine all_congr_mem fun i hi => ?_
  rw [List.mem_range'_1] at hi
  rw [liveEff_eq_fast hi.1 (by omega), getD_segOps hi.1 (by omega)]
  congr 1
  refine all_congr_mem fun a _ => ?_
  by_cases ha : a < i
  · by_cases hs : s.start ≤ a
    · rw [liveEff_eq_fast hs (by omega)]
    · simp [hs]
  · simp [ha]

/-- The result check. -/
theorem segResultOk_eq_fast [DecidableEq α] (C : ComposeCkpt α) (W : CertWeight)
    (ops : List SlpOp) (j : ℕ) (st : ComposeState α) :
    C.segResultOk W ops j st = segResultFast C W ops j st := by
  unfold ComposeCkpt.segResultOk segResultFast
  cases C.segs[j]? with
  | none => rfl
  | some s =>
  cases C.metas[j + 1]? with
  | none => rfl
  | some m' =>
  dsimp only
  congr 1
  refine all_congr_mem fun e _ => ?_
  by_cases h₁ : s.start ≤ e
  · by_cases h₂ : e < s.stop
    · rw [liveEff_eq_fast h₁ h₂]
      -- the two bodies' matchers are distinct auxiliary definitions
      rfl
    · simp [h₂]
  · simp [h₁]

/-- **The landed segment check equals the fast one.** -/
theorem segOk_eq_fast [DecidableEq α] (C : ComposeCkpt α) (n : ℕ) (ops : List SlpOp)
    (K : CertEmbedding α) (wit : Witnesses α) (W : CertWeight) (cfg : ModelConfig α)
    (pe : PiEnclosure α) (j : ℕ) :
    C.segOk n ops K wit W cfg pe j = segOkFast C n ops K wit W cfg pe j := by
  unfold ComposeCkpt.segOk segOkFast
  rw [segPrefixOk_eq_fast]
  cases C.segs[j]? with
  | none => rfl
  | some s =>
  cases C.metas[j]? with
  | none => rfl
  | some m =>
  dsimp only
  cases shadowRun n K wit W cfg pe s (some (ComposeState.seed W m C s.imports)) (s.ops ops) with
  | none => rfl
  | some st =>
    dsimp only
    rw [segResultOk_eq_fast]

end KAM.LG00Cert
