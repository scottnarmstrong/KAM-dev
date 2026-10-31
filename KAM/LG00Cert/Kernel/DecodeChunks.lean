/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Kernel.PartMemo

/-!
# LG00-CERT: the decode of a real part in chunks of product slots

The decode of a packed real part (`PackedAdvice.targetTerms`, `PackedAdvice.remainderBound`) is
linear in the dense product length. Here it is cut into chunks of consecutive product slots
`[lo, lo + len)`: `targetChunk` (the nonzero target terms of the chunk) and `remChunk` (the
chunk's part of the remainder numerator, at a given degree bound `D`). `targetChunk_append` and
`remChunk_append` join adjacent chunks; `targetTerms_eq_chunk` and `remainderBound_eq_chunk` are the
whole decode as one chunk.

`chunkOk` checks one chunk against literals and bounds its slot degrees by `D`, reading the advice
through the lookup (one kernel run per chunk); `partHeadOk` checks the rest of `packedRealMemo` (the
operands' slots, the prefix of the sparse check, the product length, and a slot of degree `D`), so
`D` is the largest slot degree (`maxSlotDeg_eq`) without a pass over every slot. `realPart_of_chunks` gives the real
part from its head and chunks. Computation-only: no landed definition changes.
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate CertArith

/-! ### Chunks of the decode -/

/-- The nonzero target terms of the product slots `[lo, lo + len)`. -/
def targetChunk (adv : PackedAdvice) (lo len : ℕ) : List (CertKey × ℤ) :=
  ((List.range' lo len).zip ((adv.combined.drop lo).take len)).filterMap adv.targetEntry

/-- The remainder summand of product slot `i` at the degree bound `D`. -/
def remTerm (adv : PackedAdvice) (W : CertWeight) (D i : ℕ) : ℕ :=
  adv.slotErr i * W.w.num.toNat ^ adv.slotDeg i * W.w.den ^ (D - adv.slotDeg i)

/-- The remainder numerator of the product slots `[lo, lo + len)` at the degree bound `D`. -/
def remChunk (adv : PackedAdvice) (W : CertWeight) (D lo len : ℕ) : ℕ :=
  ((List.range' lo len).map (remTerm adv W D)).sum

theorem targetTerms_eq_chunk (adv : PackedAdvice) :
    adv.targetTerms = targetChunk adv 0 adv.prodLen := by
  unfold PackedAdvice.targetTerms targetChunk
  rw [List.drop_zero, List.take_of_length_le (le_of_eq adv.combined_length),
    List.range_eq_range']

theorem remainderBound_eq_chunk (adv : PackedAdvice) (W : CertWeight) (P2 : ℕ) :
    adv.remainderBound W P2 = ((remChunk adv W adv.maxSlotDeg 0 adv.prodLen : ℕ) : ℚ) /
      ((W.w.den ^ adv.maxSlotDeg * 2 ^ P2 : ℕ) : ℚ) := by
  unfold PackedAdvice.remainderBound remChunk
  rw [packRangeSum_eq, ← list_sum_map_range_eq, List.range_eq_range']
  simp only [Nat.zero_add]
  rfl

theorem targetChunk_zero (adv : PackedAdvice) (lo : ℕ) : targetChunk adv lo 0 = [] := by
  simp [targetChunk]

theorem remChunk_zero (adv : PackedAdvice) (W : CertWeight) (D lo : ℕ) :
    remChunk adv W D lo 0 = 0 := by
  simp [remChunk]

theorem targetChunk_append (adv : PackedAdvice) {lo a : ℕ} (b : ℕ) (h : lo + a ≤ adv.prodLen) :
    targetChunk adv lo (a + b) = targetChunk adv lo a ++ targetChunk adv (lo + a) b := by
  unfold targetChunk
  rw [← List.range'_append, List.take_add, List.drop_drop, List.zip_append, List.filterMap_append,
    Nat.one_mul]
  simp only [List.length_range', List.length_take, List.length_drop, adv.combined_length]
  omega

theorem remChunk_append (adv : PackedAdvice) (W : CertWeight) (D lo a b : ℕ) :
    remChunk adv W D lo (a + b) = remChunk adv W D lo a + remChunk adv W D (lo + a) b := by
  unfold remChunk
  rw [← List.range'_append, List.map_append, List.sum_append, Nat.one_mul]

theorem foldr_max_le {l : List ℕ} {D : ℕ} (h : ∀ x ∈ l, x ≤ D) : l.foldr max 0 ≤ D := by
  induction l with
  | nil => exact Nat.zero_le D
  | cons y l ih =>
    rw [List.foldr_cons]
    exact max_le (h y (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem packRangeMax_le (f : ℕ → ℕ) (fuel : ℕ) {D : ℕ} : ∀ base size : ℕ,
    (∀ q < size, f (base + q) ≤ D) → packRangeMax f fuel base size ≤ D := by
  induction fuel with
  | zero =>
    intro base size h
    refine foldr_max_le fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact h q (List.mem_range.mp hq)
  | succ fuel ih =>
    intro base size h
    rw [packRangeMax]
    split_ifs with hs
    · refine foldr_max_le fun x hx => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact h q (List.mem_range.mp hq)
    · refine max_le (ih base (size / 2) fun q hq => h q (by omega))
        (ih (base + size / 2) (size - size / 2) fun q hq => ?_)
      rw [show base + size / 2 + q = base + (size / 2 + q) by omega]
      exact h _ (by omega)

/-- The largest slot degree from a bound on every slot and a slot attaining it. -/
theorem maxSlotDeg_eq (adv : PackedAdvice) {D i₀ : ℕ}
    (hle : ∀ i, i < adv.prodLen → adv.slotDeg i ≤ D) (hi₀ : i₀ < adv.prodLen)
    (h₀ : adv.slotDeg i₀ = D) : adv.maxSlotDeg = D := by
  unfold PackedAdvice.maxSlotDeg
  refine le_antisymm (packRangeMax_le _ _ 0 _ fun q hq => ?_) ?_
  · rw [Nat.zero_add]
    exact hle q hq
  · have := le_packRangeMax adv.slotDeg adv.prodLen 0 adv.prodLen i₀ hi₀
    rwa [Nat.zero_add, h₀] at this

/-! ### Checked chunks -/

/-- A chunk: its number of product slots, its target terms and its remainder numerator. -/
abbrev Chunk : Type := ℕ × List (CertKey × ℤ) × ℕ

variable {α : Type} [CertArith α]

/-- One chunk of real part `q` of the product `key`, at the degree bound `D`, from slot `lo`. -/
def chunkOk (cfg : ModelConfig α) (W : CertWeight) (key : ProductKey) (q : Fin 4) (D lo : ℕ)
    (c : Chunk) : Bool :=
  match adviceLookup cfg.advice key with
  | some (.packed _ rr ii ri ir) =>
    decide (targetChunk (partAdv rr ii ri ir q) lo c.1 = c.2.1) &&
      decide (remChunk (partAdv rr ii ri ir q) W D lo c.1 = c.2.2) &&
      (List.range' lo c.1).all fun i => decide ((partAdv rr ii ri ir q).slotDeg i ≤ D)
  | _ => false

/-- Consecutive checked chunks from slot `lo`. -/
def ChunksOk (cfg : ModelConfig α) (W : CertWeight) (key : ProductKey) (q : Fin 4) (D : ℕ) :
    ℕ → List Chunk → Prop
  | _, [] => True
  | lo, c :: cs => chunkOk cfg W key q D lo c = true ∧ ChunksOk cfg W key q D (lo + c.1) cs

omit [CertArith α] in
theorem ChunksOk.nil {cfg : ModelConfig α} {W : CertWeight} {key : ProductKey} {q : Fin 4}
    {D lo : ℕ} : ChunksOk cfg W key q D lo [] := trivial

omit [CertArith α] in
theorem ChunksOk.cons {cfg : ModelConfig α} {W : CertWeight} {key : ProductKey} {q : Fin 4}
    {D lo : ℕ} {c : Chunk} {cs : List Chunk} (h : chunkOk cfg W key q D lo c = true)
    (t : ChunksOk cfg W key q D (lo + c.1) cs) : ChunksOk cfg W key q D lo (c :: cs) := ⟨h, t⟩

/-- The number of product slots of the chunks. -/
def chunksLen (cs : List Chunk) : ℕ := (cs.map fun c => c.1).sum

/-- The target terms of the chunks. -/
def chunksTerms (cs : List Chunk) : List (CertKey × ℤ) := (cs.map fun c => c.2.1).flatten

/-- The remainder numerator of the chunks. -/
def chunksRem (cs : List Chunk) : ℕ := (cs.map fun c => c.2.2).sum

/-- The real part `(terms, remainder)` of the chunks with the mantissa precision `P` and degree
bound `D`. -/
def chunksPart (W : CertWeight) (P D : ℕ) (cs : List Chunk) : List (CertKey × ℤ) × ℚ :=
  (chunksTerms cs, ((chunksRem cs : ℕ) : ℚ) / ((W.w.den ^ D * 2 ^ (2 * P) : ℕ) : ℚ))

omit [CertArith α] in
theorem decode_of_chunks {cfg : ModelConfig α} {W : CertWeight} {key : ProductKey} {q : Fin 4}
    {D P : ℕ} {rr ii ri ir : PackedAdvice}
    (hk : adviceLookup cfg.advice key = some (.packed P rr ii ri ir)) :
    ∀ (cs : List Chunk) (lo : ℕ), ChunksOk cfg W key q D lo cs →
      lo + chunksLen cs ≤ (partAdv rr ii ri ir q).prodLen →
      targetChunk (partAdv rr ii ri ir q) lo (chunksLen cs) = chunksTerms cs ∧
        remChunk (partAdv rr ii ri ir q) W D lo (chunksLen cs) = chunksRem cs ∧
        ∀ i, lo ≤ i → i < lo + chunksLen cs → (partAdv rr ii ri ir q).slotDeg i ≤ D
  | [], lo, _, _ => ⟨targetChunk_zero _ lo, remChunk_zero _ W D lo, fun i h₁ h₂ => by
      simp [chunksLen] at h₂; omega⟩
  | c :: cs, lo, h, hlen => by
    obtain ⟨hc, ht⟩ := h
    have hlen' : chunksLen (c :: cs) = c.1 + chunksLen cs := by simp [chunksLen]
    rw [hlen'] at hlen ⊢
    have ih := decode_of_chunks hk cs (lo + c.1) ht (by omega)
    simp only [chunkOk, hk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hT, hR⟩, hdeg⟩ := hc
    refine ⟨?_, ?_, fun i h₁ h₂ => ?_⟩
    · rw [targetChunk_append _ _ (by omega), hT, ih.1]
      simp [chunksTerms]
    · rw [remChunk_append, hR, ih.2.1]
      simp [chunksRem]
    · by_cases hi : i < lo + c.1
      · simp only [List.all_eq_true, decide_eq_true_eq, List.mem_range'_1] at hdeg
        exact hdeg i ⟨h₁, hi⟩
      · exact ih.2.2 i (by omega) (by omega)

/-- The head of real part `q` of the product `key` (everything of `packedRealMemo` except the
decode): the precision `P`, nonempty factors with every key slotted, the prefix of the sparse
check, the product length `len`, and a slot `i₀` of degree `D`. -/
def partHeadOk (cfg : ModelConfig α) (key : ProductKey) (a b : CertPoly α) (q : Fin 4)
    (P D i₀ len : ℕ) : Bool :=
  match adviceLookup cfg.advice key with
  | some (.packed P' rr ii ri ir) =>
    decide (P' = P) &&
      !((partX (mantsOf cfg.toMant P' a) q).isEmpty || (partY (mantsOf cfg.toMant P' b) q).isEmpty) &&
      ((partAdv rr ii ri ir q).la.allSlots (partX (mantsOf cfg.toMant P' a) q) &&
        (partAdv rr ii ri ir q).lb.allSlots (partY (mantsOf cfg.toMant P' b) q) &&
        checkPackedSpPrefix (partAdv rr ii ri ir q)
          ((partAdv rr ii ri ir q).la.slotTerms (partX (mantsOf cfg.toMant P' a) q))
          ((partAdv rr ii ri ir q).lb.slotTerms (partY (mantsOf cfg.toMant P' b) q))) &&
      decide (i₀ < len) && decide ((partAdv rr ii ri ir q).slotDeg i₀ = D) &&
      decide ((partAdv rr ii ri ir q).prodLen = len)
  | _ => false

/-- **A real part from its head and its chunks.** -/
theorem realPart_of_chunks {W : CertWeight} {cfg : ModelConfig α} {key : ProductKey}
    {a b : CertPoly α} {q : Fin 4} {P D i₀ : ℕ} {cs : List Chunk}
    (hhead : partHeadOk cfg key a b q P D i₀ (chunksLen cs) = true)
    (hcs : ChunksOk cfg W key q D 0 cs) :
    realPart W cfg key a b q = some (chunksPart W P D cs) := by
  unfold partHeadOk at hhead
  unfold realPart
  cases hk : adviceLookup cfg.advice key with
  | none => rw [hk] at hhead; exact absurd hhead (by simp)
  | some adv =>
    cases adv with
    | direct => rw [hk] at hhead; exact absurd hhead (by simp)
    | packed P' rr ii ri ir =>
      rw [hk] at hhead
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        Bool.or_eq_false_iff] at hhead
      obtain ⟨⟨⟨⟨⟨rfl, hne⟩, hpre⟩, hi₀⟩, h₀⟩, hlen⟩ := hhead
      dsimp only
      have hdec := decode_of_chunks (W := W) (q := q) (D := D) hk cs 0 hcs (by omega)
      have hD := maxSlotDeg_eq _ (fun i hi => hdec.2.2 i (Nat.zero_le i) (by omega)) (by omega) h₀
      unfold packedRealMemo
      simp only [hne.1, hne.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hpre]
      rw [targetTerms_eq_chunk, remainderBound_eq_chunk, hD, hlen, hdec.1, hdec.2.1]
      rfl

end KAM.LG00Cert
