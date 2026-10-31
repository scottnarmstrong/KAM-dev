/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.Kernel.ProductSplit
public import KAM.CertificateSharp.Kernel.SegOne

/-!
# LG00-CERT: packed products with memoized shards, and one-op product segments

The landed `CertModel.polyProduct` evaluates a packed product in one run: the sparse shard check
`checkPackedSp` (the heavy part), then the decode. Here the shard check is memoized in groups
(`groupOk`, one kernel run per group, each reading the advice and the operands' mantissas itself),
and everything else is evaluated by `polyProductMemo`, the landed body with the shard check removed
(`packedRealMemo`). `polyProduct_eq_memo` recovers the landed product from the group facts.

`prodSegOk` is the whole check of a one-op segment `[.mul a b]` (prefix, the step with the memoized
product, the result against the ledger) and `segOk_of_prodSegOk` gives the landed `segOk`
(through `ComposeCkpt.segOk_one_of`). Computation-only: no landed definition changes.
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate CertArith

variable {α : Type} [CertArith α]

/-! ### Memoized real parts -/

/-- The real and imaginary mantissa lists of a polynomial (empty if the decoder fails). -/
def mantsOf (dec : ℕ → α → Option ℤ) (P : ℕ) (a : CertPoly α) :
    List (CertKey × ℤ) × List (CertKey × ℤ) :=
  (a.toMants dec P).getD ([], [])

/-- The advice of real part `q` (`rr`, `ii`, `ri`, `ir`). -/
def partAdv (rr ii ri ir : PackedAdvice) : Fin 4 → PackedAdvice
  | 0 => rr | 1 => ii | 2 => ri | 3 => ir

/-- The left factor of real part `q`. -/
def partX (ma : List (CertKey × ℤ) × List (CertKey × ℤ)) : Fin 4 → List (CertKey × ℤ)
  | 0 => ma.1 | 1 => ma.2 | 2 => ma.1 | 3 => ma.2

/-- The right factor of real part `q`. -/
def partY (mb : List (CertKey × ℤ) × List (CertKey × ℤ)) : Fin 4 → List (CertKey × ℤ)
  | 0 => mb.1 | 1 => mb.2 | 2 => mb.2 | 3 => mb.1

/-- One group `g` of shards of real part `q` of the product `key` (true for an empty factor and
for advice that is not packed). -/
def groupOk (cfg : ModelConfig α) (key : ProductKey) (a b : CertPoly α) (q : Fin 4)
    (g : List ℕ) : Bool :=
  match adviceLookup cfg.advice key with
  | some (.packed P rr ii ri ir) =>
    (partX (mantsOf cfg.toMant P a) q).isEmpty || (partY (mantsOf cfg.toMant P b) q).isEmpty ||
      g.all (checkShardAt (partAdv rr ii ri ir q)
        ((partAdv rr ii ri ir q).la.slotTerms (partX (mantsOf cfg.toMant P a) q))
        ((partAdv rr ii ri ir q).lb.slotTerms (partY (mantsOf cfg.toMant P b) q)))
  | _ => true

/-- The groups of real part `q` cover its shards. -/
def coverOk (cfg : ModelConfig α) (key : ProductKey) (q : Fin 4) (groups : List (List ℕ)) :
    Bool :=
  match adviceLookup cfg.advice key with
  | some (.packed _ rr ii ri ir) =>
    (partAdv rr ii ri ir q).shardRange.all fun s => groups.any fun g => g.contains s
  | _ => true

/-- `packedRealProduct` with the sparse shard check removed. -/
def packedRealMemo (adv : PackedAdvice) (W : CertWeight) (P2 : ℕ)
    (x y : List (CertKey × ℤ)) : Option (List (CertKey × ℤ) × ℚ) :=
  if x.isEmpty || y.isEmpty then some ([], 0) else
    if adv.la.allSlots x && adv.lb.allSlots y &&
        checkPackedSpPrefix adv (adv.la.slotTerms x) (adv.lb.slotTerms y) then
      some (adv.targetTerms, adv.remainderBound W P2)
    else none

/-- `CertPoly.mulPacked` with `packedRealMemo` (the landed body otherwise). -/
def mulPackedMemo (dec : ℕ → α → Option ℤ) (W : CertWeight) (P : ℕ)
    (rr ii ri ir : PackedAdvice) (a b : CertPoly α) : Option (CertPoly α × α) :=
  (a.toMants dec P).bind fun ma => (b.toMants dec P).bind fun mb =>
  (packedRealMemo rr W (2 * P) ma.1 mb.1).bind fun pRR =>
  (packedRealMemo ii W (2 * P) ma.2 mb.2).bind fun pII =>
  (packedRealMemo ri W (2 * P) ma.1 mb.2).bind fun pRI =>
  (packedRealMemo ir W (2 * P) ma.2 mb.1).bind fun pIR =>
  (dyadicTerms (2 * P) rr.scale (fun v => ⟨v, ofInt 0⟩) pRR.1).bind fun tRR =>
  (dyadicTerms (2 * P) ii.scale (fun v => ⟨v, ofInt 0⟩)
    (pII.1.map fun t => (t.1, -t.2))).bind fun tII =>
  (dyadicTerms (2 * P) ri.scale (fun v => ⟨ofInt 0, v⟩) pRI.1).bind fun tRI =>
  (dyadicTerms (2 * P) ir.scale (fun v => ⟨ofInt 0, v⟩) pIR.1).bind fun tIR =>
  some (⟨tRR ++ tII ++ tRI ++ tIR⟩, ofRatUp (pRR.2 + pII.2 + pRI.2 + pIR.2))

/-- `CertModel.polyProduct` with `mulPackedMemo` (the landed body otherwise). -/
def polyProductMemo (W : CertWeight) (cfg : ModelConfig α) (key : ProductKey)
    (a b : CertPoly α) : Option (List (ErrTerm α) × α) :=
  if a.isConst then some (directItems a.terms b.terms, ofInt 0)
  else if b.isConst then some (directItems b.terms a.terms, ofInt 0)
  else
    match adviceLookup cfg.advice key with
    | some .direct => some (directItems a.terms b.terms, ofInt 0)
    | some (.packed P rr ii ri ir) =>
      match mulPackedMemo cfg.toMant W P rr ii ri ir a b with
      | some out => some (out.1.toErrTerms, out.2)
      | none => none
    | none => none

/-! ### Soundness -/

theorem packedRealProduct_of_memo {adv : PackedAdvice} {W : CertWeight} {P2 : ℕ}
    {x y : List (CertKey × ℤ)} {groups : List (List ℕ)} {r : List (CertKey × ℤ) × ℚ}
    (hcov : (adv.shardRange.all fun s => groups.any fun g => g.contains s) = true)
    (hg : ∀ g ∈ groups, (x.isEmpty || y.isEmpty ||
      g.all (checkShardAt adv (adv.la.slotTerms x) (adv.lb.slotTerms y))) = true)
    (h : packedRealMemo adv W P2 x y = some r) : packedRealProduct adv W P2 x y = some r := by
  unfold packedRealMemo at h
  by_cases he : (x.isEmpty || y.isEmpty) = true
  · simp only [he, ↓reduceIte] at h
    rw [← h]
    simp only [Bool.or_eq_true] at he
    rcases he with hx | hy
    · exact packedRealProduct_eq_nil_left adv W P2 y hx
    · exact packedRealProduct_eq_nil_right adv W P2 x hy
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with hp
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at he
    simp only [Bool.and_eq_true] at hp
    obtain ⟨⟨ha, hb⟩, hpre⟩ := hp
    refine packedRealProduct_eq_of_sparse adv W P2 x y he.1 he.2 ha hb
      (checkPackedSp_of_groups adv _ _ groups hpre ?_ ?_)
    · intro s hs
      simp only [List.all_eq_true, List.any_eq_true, List.contains_iff_mem] at hcov
      obtain ⟨g, hg', hsg⟩ := hcov s hs
      exact ⟨g, hg', by simpa using hsg⟩
    · intro g hgm
      have := hg g hgm
      simpa [he.1, he.2] using this

theorem mulPacked_of_memo {dec : ℕ → α → Option ℤ} {W : CertWeight} {P : ℕ}
    {rr ii ri ir : PackedAdvice} {a b : CertPoly α} {G : Fin 4 → List (List ℕ)}
    (hcov : ∀ q, ((partAdv rr ii ri ir q).shardRange.all fun s =>
      (G q).any fun g => g.contains s) = true)
    (hg : ∀ q, ∀ g ∈ G q, ((partX (mantsOf dec P a) q).isEmpty ||
      (partY (mantsOf dec P b) q).isEmpty ||
      g.all (checkShardAt (partAdv rr ii ri ir q)
        ((partAdv rr ii ri ir q).la.slotTerms (partX (mantsOf dec P a) q))
        ((partAdv rr ii ri ir q).lb.slotTerms (partY (mantsOf dec P b) q)))) = true)
    {out : CertPoly α × α} (h : mulPackedMemo dec W P rr ii ri ir a b = some out) :
    CertPoly.mulPacked dec W P rr ii ri ir a b = some out := by
  unfold mulPackedMemo at h
  unfold CertPoly.mulPacked
  cases hma : a.toMants dec P with
  | none => rw [hma] at h; exact absurd h (by simp)
  | some ma =>
  cases hmb : b.toMants dec P with
  | none => rw [hma, hmb] at h; exact absurd h (by simp)
  | some mb =>
  have em : mantsOf dec P a = ma := by simp [mantsOf, hma]
  have emb : mantsOf dec P b = mb := by simp [mantsOf, hmb]
  rw [hma, hmb] at h
  simp only [Option.bind_some] at h ⊢
  have p : ∀ q : Fin 4, ∀ r, packedRealMemo (partAdv rr ii ri ir q) W (2 * P) (partX ma q)
      (partY mb q) = some r →
      packedRealProduct (partAdv rr ii ri ir q) W (2 * P) (partX ma q) (partY mb q) = some r := by
    intro q r hr
    refine packedRealProduct_of_memo (hcov q) (fun g hgm => ?_) hr
    have := hg q g hgm
    rwa [em, emb] at this
  cases h0 : packedRealMemo rr W (2 * P) ma.1 mb.1 with
  | none => rw [h0] at h; exact absurd h (by simp)
  | some pRR =>
  cases h1 : packedRealMemo ii W (2 * P) ma.2 mb.2 with
  | none => rw [h0, h1] at h; exact absurd h (by simp)
  | some pII =>
  cases h2 : packedRealMemo ri W (2 * P) ma.1 mb.2 with
  | none => rw [h0, h1, h2] at h; exact absurd h (by simp)
  | some pRI =>
  cases h3 : packedRealMemo ir W (2 * P) ma.2 mb.1 with
  | none => rw [h0, h1, h2, h3] at h; exact absurd h (by simp)
  | some pIR =>
  rw [h0, h1, h2, h3] at h
  have e0 : packedRealProduct rr W (2 * P) ma.1 mb.1 = some pRR := p 0 pRR h0
  have e1 : packedRealProduct ii W (2 * P) ma.2 mb.2 = some pII := p 1 pII h1
  have e2 : packedRealProduct ri W (2 * P) ma.1 mb.2 = some pRI := p 2 pRI h2
  have e3 : packedRealProduct ir W (2 * P) ma.2 mb.1 = some pIR := p 3 pIR h3
  rw [e0, e1, e2, e3]
  exact h

theorem polyProduct_eq_memo {W : CertWeight} {cfg : ModelConfig α} {key : ProductKey}
    {a b : CertPoly α} {G : Fin 4 → List (List ℕ)}
    (hcov : ∀ q, coverOk cfg key q (G q) = true)
    (hg : ∀ q, ∀ g ∈ G q, groupOk cfg key a b q g = true)
    {out : List (ErrTerm α) × α} (h : polyProductMemo W cfg key a b = some out) :
    CertModel.polyProduct W cfg key a b = some out := by
  unfold polyProductMemo at h
  unfold CertModel.polyProduct
  split_ifs at h ⊢ with ha hb
  · exact h
  · exact h
  · cases hk : adviceLookup cfg.advice key with
    | none => rw [hk] at h; exact absurd h (by simp)
    | some adv =>
      rw [hk] at h
      cases adv with
      | direct => exact h
      | packed P rr ii ri ir =>
        dsimp only at h ⊢
        cases hm : mulPackedMemo cfg.toMant W P rr ii ri ir a b with
        | none => rw [hm] at h; exact absurd h (by simp)
        | some o =>
          rw [hm] at h
          have hcov' : ∀ q, ((partAdv rr ii ri ir q).shardRange.all fun s =>
              (G q).any fun g => g.contains s) = true := by
            intro q
            have := hcov q
            simpa [coverOk, hk] using this
          have hg' := fun q g hgm => by
            have := hg q g hgm
            simpa only [groupOk, hk] using this
          rw [mulPacked_of_memo hcov' hg' hm]
          exact h

/-! ### One-op product segments -/

/-- The model of `mulN` from a polynomial product `out` (the landed body of `CertModel.mulN`). -/
def mulNOf (W : CertWeight) (cfg : ModelConfig α) (a : CertModel α) (na : α) (b : CertModel α)
    (nb : α) (out : List (ErrTerm α) × α) : CertModel α :=
  ⟨a.deg + b.deg, truncPoly cfg.cutoff out.1,
    upAdd (upAdd out.2 (errRadius W (out.1.map (truncErr cfg.cutoff))))
      (upAdd (upAdd (crossUp na b.rad) (crossUp nb a.rad)) (upMul a.rad b.rad))⟩

/-- The whole check of the one-op segment `j = [.mul a b]` with its product memoized. -/
def prodSegOk [DecidableEq α] (C : ComposeCkpt α) (ops : List SlpOp) (W : CertWeight)
    (cfg : ModelConfig α) (j a b : ℕ) : Bool :=
  match C.segs[j]?, C.metas[j]? with
  | some s, some m =>
    opsBeq (s.ops ops) [.mul a b] && C.segPrefixOk ops j && s.live.contains m.len &&
      s.imports.contains a && decide (a < m.len) && s.imports.contains b &&
      decide (b < m.len) &&
      match polyProductMemo W cfg [0, m.len] (C.slotPair W a).1.poly
          (C.slotPair W b).1.poly with
      | some out => C.segResultOk W ops j ((ComposeState.seed W m C s.imports).pushSlot W
          (mulNOf W cfg (C.slotPair W a).1 (C.slotPair W a).2 (C.slotPair W b).1
            (C.slotPair W b).2 out))
      | none => false
  | _, _ => false

theorem segOk_of_prodSegOk [DecidableEq α] {C : ComposeCkpt α} {n : ℕ} {ops : List SlpOp}
    {K : CertEmbedding α} {wit : Witnesses α} {W : CertWeight} {cfg : ModelConfig α}
    {pe : PiEnclosure α} {j a b len : ℕ} {G : Fin 4 → List (List ℕ)}
    (hlen : (C.metas[j]?.map ComposeMeta.len) = some len)
    (hcov : ∀ q, coverOk cfg [0, len] q (G q) = true)
    (hg : ∀ q, ∀ g ∈ G q,
      groupOk cfg [0, len] (C.slotPair W a).1.poly (C.slotPair W b).1.poly q g = true)
    (h : prodSegOk C ops W cfg j a b = true) : C.segOk n ops K wit W cfg pe j = true := by
  unfold prodSegOk at h
  cases hs : C.segs[j]? with
  | none => rw [hs] at h; exact absurd h (by simp)
  | some s =>
  cases hm : C.metas[j]? with
  | none => rw [hs, hm] at h; exact absurd h (by simp)
  | some m =>
  rw [hs, hm] at h
  rw [hm] at hlen
  simp only [Option.map_some, Option.some.injEq] at hlen
  subst hlen
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hops, hpre⟩, hlive⟩, ha⟩, hal⟩, hb⟩, hbl⟩, hres⟩ := h
  cases hp : polyProductMemo W cfg [0, m.len] (C.slotPair W a).1.poly (C.slotPair W b).1.poly with
  | none => rw [hp] at hres; exact absurd hres (by simp)
  | some out =>
  rw [hp] at hres
  have hpp := polyProduct_eq_memo hcov hg hp
  refine ComposeCkpt.segOk_one_of hs hm (eq_of_opsBeq hops) hpre ?_ hres
  rw [shadowStep_of_live n K wit W cfg pe hlive, composeStep_mul_eq,
    seed_slot_of_mem W m C ha hal, seed_slot_of_mem W m C hb hbl]
  show some ((ComposeState.seed W m C s.imports).pushSlot W (CertModel.mulN W cfg [0, m.len]
    (C.slotPair W a).1 (C.slotPair W a).2 (C.slotPair W b).1 (C.slotPair W b).2)) = _
  rw [CertModel.mulN_eq_of_polyProduct W cfg [0, m.len] _ _ _ _ hpp]
  rfl

end KAM.LG00Cert
