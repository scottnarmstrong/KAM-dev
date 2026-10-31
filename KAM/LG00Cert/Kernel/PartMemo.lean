/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Kernel.ProductMemo

/-!
# LG00-CERT: packed products with memoized real parts

A packed product has four real parts (`rr`, `ii`, `ri`, `ir`). Each part is checked by its shard
groups (`groupOk`) and decoded (`packedRealMemo`: the target terms and the remainder bound, linear in
the dense product length). Here the decode of each part is memoized as well (`realPart`, one kernel
run per part), and the rest of the product (the dyadic terms, the truncation and the radius) is
evaluated by `polyProductParts` from the four parts. `polyProduct_eq_parts` recovers the landed
`CertModel.polyProduct`, `mul_eq_of_parts` the landed `CertModel.mul`, and `segOk_of_partsSegOk`
the landed `segOk` of a one-op product segment. Computation-only: no landed definition changes.
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate CertArith

variable {α : Type} [CertArith α]

/-- The real part `q` of the packed product `key` of `a` and `b` (`none` unless packed). -/
def realPart (W : CertWeight) (cfg : ModelConfig α) (key : ProductKey) (a b : CertPoly α)
    (q : Fin 4) : Option (List (CertKey × ℤ) × ℚ) :=
  match adviceLookup cfg.advice key with
  | some (.packed P rr ii ri ir) =>
    packedRealMemo (partAdv rr ii ri ir q) W (2 * P) (partX (mantsOf cfg.toMant P a) q)
      (partY (mantsOf cfg.toMant P b) q)
  | _ => none

/-- `mulPackedMemo` with its four real parts `R` given. -/
def mulPackedParts (dec : ℕ → α → Option ℤ) (P : ℕ) (rr ii ri ir : PackedAdvice)
    (a b : CertPoly α) (R : Fin 4 → List (CertKey × ℤ) × ℚ) : Option (CertPoly α × α) :=
  (a.toMants dec P).bind fun _ => (b.toMants dec P).bind fun _ =>
  (dyadicTerms (2 * P) rr.scale (fun v => ⟨v, ofInt 0⟩) (R 0).1).bind fun tRR =>
  (dyadicTerms (2 * P) ii.scale (fun v => ⟨v, ofInt 0⟩)
    ((R 1).1.map fun t => (t.1, -t.2))).bind fun tII =>
  (dyadicTerms (2 * P) ri.scale (fun v => ⟨ofInt 0, v⟩) (R 2).1).bind fun tRI =>
  (dyadicTerms (2 * P) ir.scale (fun v => ⟨ofInt 0, v⟩) (R 3).1).bind fun tIR =>
  some (⟨tRR ++ tII ++ tRI ++ tIR⟩, ofRatUp ((R 0).2 + (R 1).2 + (R 2).2 + (R 3).2))

/-- `polyProductMemo` with `mulPackedParts` (the landed body otherwise). -/
def polyProductParts (cfg : ModelConfig α) (key : ProductKey) (a b : CertPoly α)
    (R : Fin 4 → List (CertKey × ℤ) × ℚ) : Option (List (ErrTerm α) × α) :=
  if a.isConst then some (directItems a.terms b.terms, ofInt 0)
  else if b.isConst then some (directItems b.terms a.terms, ofInt 0)
  else
    match adviceLookup cfg.advice key with
    | some .direct => some (directItems a.terms b.terms, ofInt 0)
    | some (.packed P rr ii ri ir) =>
      match mulPackedParts cfg.toMant P rr ii ri ir a b R with
      | some out => some (out.1.toErrTerms, out.2)
      | none => none
    | none => none

/-- The model of `CertModel.mul` from its polynomial product (the landed body). -/
def mulModelOf (W : CertWeight) (cfg : ModelConfig α) (a b : CertModel α)
    (out : List (ErrTerm α) × α) : CertModel α :=
  mulNOf W cfg a (a.poly.supNormUp W) b (b.poly.supNormUp W) out

/-- `CertModel.mul` with its real parts given. -/
def mulParts (W : CertWeight) (cfg : ModelConfig α) (key : ProductKey) (a b : CertModel α)
    (R : Fin 4 → List (CertKey × ℤ) × ℚ) : Option (CertModel α) :=
  (polyProductParts cfg key a.poly b.poly R).map (mulModelOf W cfg a b)

/-! ### Soundness -/

theorem mulPackedMemo_eq_parts {dec : ℕ → α → Option ℤ} {W : CertWeight} {P : ℕ}
    {rr ii ri ir : PackedAdvice} {a b : CertPoly α} {R : Fin 4 → List (CertKey × ℤ) × ℚ}
    (hR : ∀ q, packedRealMemo (partAdv rr ii ri ir q) W (2 * P) (partX (mantsOf dec P a) q)
      (partY (mantsOf dec P b) q) = some (R q)) :
    mulPackedMemo dec W P rr ii ri ir a b = mulPackedParts dec P rr ii ri ir a b R := by
  unfold mulPackedMemo mulPackedParts
  cases hma : a.toMants dec P with
  | none => rfl
  | some ma =>
  cases hmb : b.toMants dec P with
  | none => rfl
  | some mb =>
  have em : mantsOf dec P a = ma := by simp [mantsOf, hma]
  have emb : mantsOf dec P b = mb := by simp [mantsOf, hmb]
  have h0 : packedRealMemo rr W (2 * P) ma.1 mb.1 = some (R 0) := by
    have := hR 0; rwa [em, emb] at this
  have h1 : packedRealMemo ii W (2 * P) ma.2 mb.2 = some (R 1) := by
    have := hR 1; rwa [em, emb] at this
  have h2 : packedRealMemo ri W (2 * P) ma.1 mb.2 = some (R 2) := by
    have := hR 2; rwa [em, emb] at this
  have h3 : packedRealMemo ir W (2 * P) ma.2 mb.1 = some (R 3) := by
    have := hR 3; rwa [em, emb] at this
  simp only [Option.bind_some, h0, h1, h2, h3]

theorem polyProductMemo_eq_parts {W : CertWeight} {cfg : ModelConfig α} {key : ProductKey}
    {a b : CertPoly α} {R : Fin 4 → List (CertKey × ℤ) × ℚ}
    (hR : ∀ q, realPart W cfg key a b q = some (R q)) :
    polyProductMemo W cfg key a b = polyProductParts cfg key a b R := by
  unfold polyProductMemo polyProductParts
  split_ifs with ha hb
  · rfl
  · rfl
  · cases hk : adviceLookup cfg.advice key with
    | none => rfl
    | some adv =>
      cases adv with
      | direct => rfl
      | packed P rr ii ri ir =>
        dsimp only
        have hR' : ∀ q, packedRealMemo (partAdv rr ii ri ir q) W (2 * P)
            (partX (mantsOf cfg.toMant P a) q) (partY (mantsOf cfg.toMant P b) q) = some (R q) := by
          intro q
          have := hR q
          simpa only [realPart, hk] using this
        rw [mulPackedMemo_eq_parts hR']
        -- the two bodies' matchers are distinct auxiliary definitions
        rfl

theorem polyProduct_eq_parts {W : CertWeight} {cfg : ModelConfig α} {key : ProductKey}
    {a b : CertPoly α} {G : Fin 4 → List (List ℕ)} {R : Fin 4 → List (CertKey × ℤ) × ℚ}
    (hcov : ∀ q, coverOk cfg key q (G q) = true)
    (hg : ∀ q, ∀ g ∈ G q, groupOk cfg key a b q g = true)
    (hR : ∀ q, realPart W cfg key a b q = some (R q))
    {out : List (ErrTerm α) × α} (h : polyProductParts cfg key a b R = some out) :
    CertModel.polyProduct W cfg key a b = some out :=
  polyProduct_eq_memo hcov hg ((polyProductMemo_eq_parts hR).trans h)

theorem CertModel.mul_eq_mulModelOf {W : CertWeight} {cfg : ModelConfig α} {key : ProductKey}
    {a b : CertModel α} {out : List (ErrTerm α) × α}
    (h : CertModel.polyProduct W cfg key a.poly b.poly = some out) :
    CertModel.mul W cfg key a b = mulModelOf W cfg a b out := by
  simp only [CertModel.mul, h, mulModelOf, mulNOf]

/-- **A product from its shard groups and real parts**: `CertModel.mul` equals `m` if the groups
cover the shards and pass, the real parts are `R`, and the product built from `R` is `m`. -/
theorem mul_eq_of_parts [DecidableEq α] {W : CertWeight} {cfg : ModelConfig α}
    {key : ProductKey} {a b : CertModel α} {G : Fin 4 → List (List ℕ)}
    {R : Fin 4 → List (CertKey × ℤ) × ℚ} {m : CertModel α}
    (hcov : ∀ q, coverOk cfg key q (G q) = true)
    (hg : ∀ q, ∀ g ∈ G q, groupOk cfg key a.poly b.poly q g = true)
    (hR : ∀ q, realPart W cfg key a.poly b.poly q = some (R q))
    (h : ((mulParts W cfg key a b R).map fun x => x.segBeq m) = some true) :
    CertModel.mul W cfg key a b = m := by
  unfold mulParts at h
  cases hp : polyProductParts cfg key a.poly b.poly R with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some out =>
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq] at h
    rw [CertModel.mul_eq_mulModelOf (polyProduct_eq_parts hcov hg hR hp)]
    exact CertModel.eq_of_segBeq h

/-! ### One-op product segments with memoized parts -/

/-- `prodSegOk` with the real parts `R` of the product given. -/
def partsSegOk [DecidableEq α] (C : ComposeCkpt α) (ops : List SlpOp) (W : CertWeight)
    (cfg : ModelConfig α) (j a b : ℕ) (R : Fin 4 → List (CertKey × ℤ) × ℚ) : Bool :=
  match C.segs[j]?, C.metas[j]? with
  | some s, some m =>
    opsBeq (s.ops ops) [.mul a b] && C.segPrefixOk ops j && s.live.contains m.len &&
      s.imports.contains a && decide (a < m.len) && s.imports.contains b &&
      decide (b < m.len) &&
      match polyProductParts cfg [0, m.len] (C.slotPair W a).1.poly (C.slotPair W b).1.poly R with
      | some out => C.segResultOk W ops j ((ComposeState.seed W m C s.imports).pushSlot W
          (mulNOf W cfg (C.slotPair W a).1 (C.slotPair W a).2 (C.slotPair W b).1
            (C.slotPair W b).2 out))
      | none => false
  | _, _ => false

theorem prodSegOk_of_partsSegOk [DecidableEq α] {C : ComposeCkpt α} {ops : List SlpOp}
    {W : CertWeight} {cfg : ModelConfig α} {j a b len : ℕ} {R : Fin 4 → List (CertKey × ℤ) × ℚ}
    (hlen : (C.metas[j]?.map ComposeMeta.len) = some len)
    (hR : ∀ q, realPart W cfg [0, len] (C.slotPair W a).1.poly (C.slotPair W b).1.poly q =
      some (R q))
    (h : partsSegOk C ops W cfg j a b R = true) : prodSegOk C ops W cfg j a b = true := by
  unfold partsSegOk at h
  unfold prodSegOk
  cases hs : C.segs[j]? with
  | none => rw [hs] at h; exact h
  | some s =>
  cases hm : C.metas[j]? with
  | none => rw [hs, hm] at h; exact h
  | some m =>
  rw [hs, hm] at h
  rw [hm] at hlen
  simp only [Option.map_some, Option.some.injEq] at hlen
  subst hlen
  dsimp only at h ⊢
  rw [polyProductMemo_eq_parts hR]
  exact h

theorem segOk_of_partsSegOk [DecidableEq α] {C : ComposeCkpt α} {n : ℕ} {ops : List SlpOp}
    {K : CertEmbedding α} {wit : Witnesses α} {W : CertWeight} {cfg : ModelConfig α}
    {pe : PiEnclosure α} {j a b len : ℕ} {G : Fin 4 → List (List ℕ)}
    {R : Fin 4 → List (CertKey × ℤ) × ℚ}
    (hlen : (C.metas[j]?.map ComposeMeta.len) = some len)
    (hcov : ∀ q, coverOk cfg [0, len] q (G q) = true)
    (hg : ∀ q, ∀ g ∈ G q,
      groupOk cfg [0, len] (C.slotPair W a).1.poly (C.slotPair W b).1.poly q g = true)
    (hR : ∀ q, realPart W cfg [0, len] (C.slotPair W a).1.poly (C.slotPair W b).1.poly q =
      some (R q))
    (h : partsSegOk C ops W cfg j a b R = true) : C.segOk n ops K wit W cfg pe j = true :=
  segOk_of_prodSegOk (K := K) (wit := wit) (pe := pe) hlen hcov hg
    (prodSegOk_of_partsSegOk hlen hR h)

end KAM.LG00Cert
