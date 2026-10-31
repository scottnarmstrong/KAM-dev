/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.Kernel.SegDefs

/-!
# LG00-CERT: the plan check of a checkpoint in chunks

The landed `ComposeCkpt.planOk` scans every segment for each import and for each ledger slot
(`ComposeCkpt.exported`), quadratic in the plan. `planOk_of_parts` assembles it from its linear head
(tiling, metadata, ascending ledger) and the two scans cut into chunks of consecutive segments and
ledger entries (`ChunkAll`), one kernel run per chunk. Computation-only: no landed definition
changes.
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate

/-- `p` holds on the consecutive chunks of sizes `ss` of `l` from position `lo`. -/
def ChunkAll {β : Type} (l : List β) (p : β → Bool) : ℕ → List ℕ → Prop
  | _, [] => True
  | lo, s :: ss => ((l.drop lo).take s).all p = true ∧ ChunkAll l p (lo + s) ss

theorem ChunkAll.nil {β : Type} {l : List β} {p : β → Bool} {lo : ℕ} : ChunkAll l p lo [] :=
  trivial

theorem ChunkAll.cons {β : Type} {l : List β} {p : β → Bool} {lo s : ℕ} {ss : List ℕ}
    (h : ((l.drop lo).take s).all p = true) (t : ChunkAll l p (lo + s) ss) :
    ChunkAll l p lo (s :: ss) := ⟨h, t⟩

theorem all_drop_of_chunkAll {β : Type} {l : List β} {p : β → Bool} :
    ∀ (ss : List ℕ) (lo : ℕ), ChunkAll l p lo ss → l.length ≤ lo + ss.sum →
      (l.drop lo).all p = true
  | [], lo, _, h => by
    rw [List.drop_of_length_le (by simpa using h)]
    rfl
  | s :: ss, lo, ⟨h₁, h₂⟩, h => by
    have ih := all_drop_of_chunkAll ss (lo + s) h₂ (by simp at h; omega)
    rw [← List.take_append_drop s (l.drop lo), List.all_append, h₁, List.drop_drop, ih]
    rfl

variable {α : Type}

/-- The import check of one segment (the landed `planOk` body). -/
def segImpOk (C : ComposeCkpt α) (s : SegSpec) : Bool :=
  s.imports.all fun a => decide (a < s.start) && C.exported a

/-- The export check of one ledger entry (the landed `planOk` body). -/
def ledExpOk (C : ComposeCkpt α) (e : ℕ × (CertModel α × α)) : Bool := C.exported e.1

/-- The linear part of `planOk`. -/
def planHeadOk (C : ComposeCkpt α) (len : ℕ) : Bool :=
  segsTile C.segs 0 len && decide (C.metas.length = C.segs.length + 1) &&
    (match C.metas[0]? with
     | some m => m.len == 0 && m.nExp == 0 && m.nInv == 0 && m.cache.isEmpty
     | none => false) &&
    ledgerAsc C.ledger

/-- **The plan check from its head and chunks.** -/
theorem planOk_of_parts {C : ComposeCkpt α} {len : ℕ} {ss ls : List ℕ}
    (hhead : planHeadOk C len = true)
    (hs : ChunkAll C.segs (segImpOk C) 0 ss) (hsl : C.segs.length ≤ 0 + ss.sum)
    (hl : ChunkAll C.ledger (ledExpOk C) 0 ls) (hll : C.ledger.length ≤ 0 + ls.sum) :
    C.planOk len = true := by
  have h₁ := all_drop_of_chunkAll ss 0 hs hsl
  have h₂ := all_drop_of_chunkAll ls 0 hl hll
  rw [List.drop_zero] at h₁ h₂
  -- `planHeadOk`'s matcher is a distinct auxiliary definition: compare by `show`
  show ((planHeadOk C len && C.segs.all (segImpOk C)) && C.ledger.all (ledExpOk C)) = true
  rw [hhead, h₁, h₂]
  rfl

end KAM.LG00Cert
