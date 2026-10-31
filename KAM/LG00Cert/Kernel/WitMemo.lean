/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Kernel.DecodeChunks
public import KAM.CertificateSharp.Kernel.SegAgree

/-!
# LG00-CERT: the fallible one-op segments with memoized witness radii

The character (cache miss), `sqrt` and `inv` steps of a composition certify a witness: its radius
needs packed products (the two exp residuals `[1, j]`, the square `[3]`, the product `[2]`). Here
each radius is proved apart from the step, its products from memoized parts
(`expResidualUp_eq_of_parts`, `sqrtWitnessRadius_eq_of_parts`, `invWitnessRadius_eq_of_parts`,
`expWitnessRadius_eq_R`, `charWitRadius_eq`), and the one-op segment check is evaluated with the radius
given (`oneSegOk`, `segOk_of_oneSegOk`; the character arm through `charSlot_eq_R`).
Computation-only: no landed definition changes.
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate CertArith

variable {α : Type} [CertArith α]

/-! ### Products from their parts -/

theorem mul_eq_of_mulParts {W : CertWeight} {cfg : ModelConfig α} {key : ProductKey}
    {a b : CertModel α} {G : Fin 4 → List (List ℕ)} {R : Fin 4 → List (CertKey × ℤ) × ℚ}
    {m : CertModel α} (hcov : ∀ q, coverOk cfg key q (G q) = true)
    (hg : ∀ q, ∀ g ∈ G q, groupOk cfg key a.poly b.poly q g = true)
    (hR : ∀ q, realPart W cfg key a.poly b.poly q = some (R q))
    (h : mulParts W cfg key a b R = some m) : CertModel.mul W cfg key a b = m := by
  unfold mulParts at h
  cases hp : polyProductParts cfg key a.poly b.poly R with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some out =>
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq] at h
    rw [CertModel.mul_eq_mulModelOf (polyProduct_eq_parts hcov hg hR hp), h]

/-! ### `inv` -/

/-- The radius of an `inv` witness `Q` from the model `u` of `Q b` (the landed body). -/
def invRadiusOf (W : CertWeight) (Q : CertPoly α) (u : CertModel α) : Option α :=
  if blt (oneSubSupUp W u) (ofInt 1) then
    (recipOneSubUp (oneSubSupUp W u)).map fun t => upMul (upMul (Q.supNormUp W) (oneSubSupUp W u)) t
  else none

theorem invWitnessRadius_eq (n : ℕ) (W : CertWeight) (cfg : ModelConfig α) (b : CertModel α)
    (Q : CertPoly α) : invWitnessRadius n W cfg b Q =
      invRadiusOf W Q (CertModel.mul W cfg [2] ⟨0, Q, ofInt 0⟩ ⟨0, b.poly, b.rad⟩) := by
  unfold invWitnessRadius invRadiusOf
  dsimp only
  split_ifs
  · rcases recipOneSubUp (oneSubSupUp W (CertModel.mul W cfg [2] ⟨0, Q, ofInt 0⟩
      ⟨0, b.poly, b.rad⟩)) with _ | t <;> rfl
  · rfl

theorem invWitnessRadius_eq_of_parts {n : ℕ} {W : CertWeight} {cfg : ModelConfig α}
    {b : CertModel α} {Q : CertPoly α} {G : Fin 4 → List (List ℕ)}
    {R : Fin 4 → List (CertKey × ℤ) × ℚ} {r : α}
    (hcov : ∀ q, coverOk cfg [2] q (G q) = true)
    (hg : ∀ q, ∀ g ∈ G q, groupOk cfg [2] Q b.poly q g = true)
    (hR : ∀ q, realPart W cfg [2] Q b.poly q = some (R q))
    (h : ((mulParts W cfg [2] ⟨0, Q, ofInt 0⟩ ⟨0, b.poly, b.rad⟩ R).bind (invRadiusOf W Q)) =
      some r) :
    invWitnessRadius n W cfg b Q = some r := by
  cases hp : mulParts W cfg [2] ⟨0, Q, ofInt 0⟩ ⟨0, b.poly, b.rad⟩ R with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some u =>
    rw [hp, Option.bind_some] at h
    rw [invWitnessRadius_eq, mul_eq_of_mulParts (a := ⟨0, Q, ofInt 0⟩) (b := ⟨0, b.poly, b.rad⟩)
      hcov hg hR hp, h]

/-! ### `sqrt` -/

/-- The radius of a `sqrt` witness `S` of `g` from the model `sq` of `W · W` (the landed body). -/
def sqrtRadiusOf (n : ℕ) (W : CertWeight) (cfg : ModelConfig α) (g : CertModel α)
    (S : SqrtWitness α) (sq : CertModel α) : Option α :=
  if decide (0 ≤ S.margin ∧ S.margin < S.anchor) &&
      ble ((sqrtAnchorDiff n W S).supBound W) (ofRatDown S.margin) &&
      blt ((sqrtRadicandDiff n W g S).supBound W) (ofRatDown (S.anchor * S.anchor)) then
    some (upMul ((CertModel.add W g (CertModel.mul W cfg [3] (constModel n (-1) 0 0) sq)).supBound
      W) (ofRatUp (1 / (S.anchor - S.margin))))
  else none

theorem sqrtWitnessRadius_eq_of_parts {n : ℕ} {W : CertWeight} {cfg : ModelConfig α}
    {g : CertModel α} {S : SqrtWitness α} {G : Fin 4 → List (List ℕ)}
    {R : Fin 4 → List (CertKey × ℤ) × ℚ} {r : α}
    (hcov : ∀ q, coverOk cfg [3] q (G q) = true)
    (hg : ∀ q, ∀ g ∈ G q, groupOk cfg [3] S.model.poly S.model.poly q g = true)
    (hR : ∀ q, realPart W cfg [3] S.model.poly S.model.poly q = some (R q))
    (h : ((mulParts W cfg [3] S.model S.model R).bind (sqrtRadiusOf n W cfg g S)) = some r) :
    sqrtWitnessRadius n W cfg g S = some r := by
  cases hp : mulParts W cfg [3] S.model S.model R with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some sq =>
    rw [hp, Option.bind_some] at h
    rw [← h]
    unfold sqrtWitnessRadius sqrtRadiusOf sqrtResidual
    rw [mul_eq_of_mulParts hcov hg hR hp]

/-! ### Exp (character) witnesses -/

/-- The landed body of `expResidualUp` after its product `pr`. -/
def expResidualOf (W : CertWeight) (g₀ E : CertPoly α) (eN : α) (j : ℕ)
    (pr : List (ErrTerm α) × α) : α :=
  upMul (ofRatUp (2 * piUpQ))
    (upAdd (upAdd (sumUp (fun t => weightTermUp W t.1 (upAdd t.2.1.normUp t.2.2))
        (mergeErrTerms (E.terms.filterMap (derivItem j)) pr.1)) pr.2)
      (crossUp eN (errRadius W (g₀.terms.filterMap (derivItem j)))))

theorem expResidualUp_eq_of_parts {W : CertWeight} {cfg : ModelConfig α} {g₀ E : CertPoly α}
    {eN : α} {j : ℕ} {G : Fin 4 → List (List ℕ)} {R : Fin 4 → List (CertKey × ℤ) × ℚ} {rs : α}
    (hcov : ∀ q, coverOk cfg [1, j] q (G q) = true)
    (hg : ∀ q, ∀ g ∈ G q, groupOk cfg [1, j] (itemsPoly (g₀.terms.filterMap (derivItem j)))
      E.negP q g = true)
    (hR : ∀ q, realPart W cfg [1, j] (itemsPoly (g₀.terms.filterMap (derivItem j))) E.negP q =
      some (R q))
    (h : ((polyProductParts cfg [1, j] (itemsPoly (g₀.terms.filterMap (derivItem j))) E.negP
      R).map (expResidualOf W g₀ E eN j)) = some rs) :
    expResidualUp W cfg g₀ E eN j = rs := by
  cases hp : polyProductParts cfg [1, j] (itemsPoly (g₀.terms.filterMap (derivItem j))) E.negP R
    with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some out =>
    rw [hp, Option.map_some, Option.some.injEq] at h
    rw [← h]
    show expResidualOf W g₀ E eN j (expResidualProduct W cfg g₀ E j) = _
    rw [expResidualProduct_eq_of_polyProduct W cfg g₀ E j (polyProduct_eq_parts hcov hg hR hp)]

/-- `expWitnessRadius` with the residuals `rs` given. -/
def expWitnessRadiusR (n : ℕ) (W : CertWeight) (cfg : ModelConfig α) (g : CertModel α)
    (E : ExpWitness α) (rs : ℕ → α) : Option α :=
  match certCExpReduced (expPinBall g).1 (expPinBall g).2 E.pinHalvings E.pinOrder with
  | some out =>
    match expm1Up cfg.halvings cfg.taylorN (g.poly.supNormUp W),
      expm1Up cfg.halvings cfg.taylorN g.rad with
    | some mB, some mη =>
      some (upAdd (upMul (upMul (upAdd (ofInt 1) mB) (upAdd (ofInt 1) mB))
          (upAdd (expPinErr E.poly out) (upMul (ofRatUp (1 / 2 + W.rho))
            (sumUp (fun j : Fin n => rs j.val) (List.finRange n)))))
        (upMul (upAdd (ofInt 1) mB) mη))
    | _, _ => none
  | none => none

theorem expWitnessRadius_eq_R {n : ℕ} {W : CertWeight} {cfg : ModelConfig α} {g : CertModel α}
    {E : ExpWitness α} {rs : ℕ → α}
    (hres : ∀ j : Fin n, expResidualUp W cfg g.poly E.poly (E.poly.supNormUp W) j.val = rs j.val) :
    expWitnessRadius n W cfg g E = expWitnessRadiusR n W cfg g E rs := by
  unfold expWitnessRadius expWitnessRadiusR
  cases hpin : certCExpReduced (expPinBall g).1 (expPinBall g).2 E.pinHalvings E.pinOrder with
  | none => rfl
  | some out =>
    dsimp only
    cases hB : expm1Up cfg.halvings cfg.taylorN (g.poly.supNormUp W) with
    | none => simp only [expWitnessRadiusOf, hB]
    | some mB =>
      cases hη : expm1Up cfg.halvings cfg.taylorN g.rad with
      | none => simp only [expWitnessRadiusOf, hB, hη]
      | some mη => rw [expWitnessRadiusOf_eq_of_residuals n W cfg g E.poly out hB hη hres]

/-- The radius of the character witness of the table key `k'` (`none` without one). -/
def charWitRadius (n : ℕ) (K : CertEmbedding α) (wit : Witnesses α) (W : CertWeight)
    (cfg : ModelConfig α) (pe : PiEnclosure α) (k' : CertKey) : Option α :=
  match findKeyIdx k' wit.charWit with
  | some (c, E) =>
    expWitnessRadius n W (cfg.forWitness 1 (wit.expWit.length + c)) (charPhaseModel n K W pe k') E
  | none => none

theorem charWitRadius_eq {n : ℕ} {K : CertEmbedding α} {wit : Witnesses α} {W : CertWeight}
    {cfg : ModelConfig α} {pe : PiEnclosure α} {k' : CertKey} {c : ℕ} {E : ExpWitness α}
    {rs : ℕ → α} {r : α} (hw : findKeyIdx k' wit.charWit = some (c, E))
    (hres : ∀ j : Fin n, expResidualUp W (cfg.forWitness 1 (wit.expWit.length + c))
      (charPhaseModel n K W pe k').poly E.poly (E.poly.supNormUp W) j.val = rs j.val)
    (h : expWitnessRadiusR n W (cfg.forWitness 1 (wit.expWit.length + c))
      (charPhaseModel n K W pe k') E rs = some r) :
    charWitRadius n K wit W cfg pe k' = some r := by
  unfold charWitRadius
  rw [hw]
  dsimp only
  rw [expWitnessRadius_eq_R hres, h]

/-- The table key `k'`, if it has a witness, has the radius `r`. -/
def WitRadiusIs (n : ℕ) (K : CertEmbedding α) (wit : Witnesses α) (W : CertWeight)
    (cfg : ModelConfig α) (pe : PiEnclosure α) (k' : CertKey) (r : α) : Prop :=
  (findKeyIdx k' wit.charWit).isSome = true → charWitRadius n K wit W cfg pe k' = some r

theorem WitRadiusIs.of_none {n : ℕ} {K : CertEmbedding α} {wit : Witnesses α} {W : CertWeight}
    {cfg : ModelConfig α} {pe : PiEnclosure α} {k' : CertKey} {r : α}
    (h : (findKeyIdx k' wit.charWit).isSome = false) : WitRadiusIs n K wit W cfg pe k' r :=
  fun h' => absurd h' (by rw [h]; decide)

theorem WitRadiusIs.of_radius {n : ℕ} {K : CertEmbedding α} {wit : Witnesses α} {W : CertWeight}
    {cfg : ModelConfig α} {pe : PiEnclosure α} {k' : CertKey} {r : α}
    (h : charWitRadius n K wit W cfg pe k' = some r) : WitRadiusIs n K wit W cfg pe k' r :=
  fun _ => h

/-- `charResolve` with the radius of the witness given. -/
def charResolveR (wit : Witnesses α) (cache : List (CertKey × CertPoly α × α)) (k' : CertKey)
    (r : α) : Option ((CertPoly α × α) × List (CertKey × CertPoly α × α)) :=
  match findKeyIdx k' cache with
  | some e => some (e.2, cache)
  | none =>
    match findKeyIdx k' wit.charWit with
    | some (_, E) => some ((E.poly, r), (k', E.poly, r) :: cache)
    | none => none

theorem charResolve_eq_R {n : ℕ} {K : CertEmbedding α} {wit : Witnesses α} {W : CertWeight}
    {cfg : ModelConfig α} {pe : PiEnclosure α} {cache : List (CertKey × CertPoly α × α)}
    {k' : CertKey} {r : α} (h : WitRadiusIs n K wit W cfg pe k' r) :
    charResolve n K wit W cfg pe cache k' = charResolveR wit cache k' r := by
  unfold charResolve charResolveR
  cases hc : findKeyIdx k' cache with
  | some e => rfl
  | none =>
    cases hw : findKeyIdx k' wit.charWit with
    | none => rfl
    | some cE =>
      obtain ⟨c, E⟩ := cE
      have hr := h (by rw [hw]; rfl)
      unfold charWitRadius at hr
      rw [hw] at hr
      dsimp only at hr ⊢
      rw [hr]

/-- `charEntry` with the radii `r₁` (key `kk`) and `r₂` (key `-kk`) given. -/
def charEntryR (wit : Witnesses α) (cache : List (CertKey × CertPoly α × α)) (kk : CertKey)
    (r₁ r₂ : α) : Option ((CertPoly α × α) × List (CertKey × CertPoly α × α)) :=
  match charResolveR wit cache kk r₁ with
  | some e => some e
  | none =>
    match charResolveR wit cache (kk.map Neg.neg) r₂ with
    | some (e, c) => some ((e.1.reflectSorted, e.2), (kk, e.1.reflectSorted, e.2) :: c)
    | none => none

/-- `charSlot` with the radii given. -/
def charSlotR (n : ℕ) (K : CertEmbedding α) (wit : Witnesses α) (W : CertWeight)
    (cache : List (CertKey × CertPoly α × α)) (k : CertKey) (r₁ r₂ : α) :
    Option (CertModel α × List (CertKey × CertPoly α × α)) :=
  match charEntryR wit cache (K.normKey n k) r₁ r₂ with
  | some (e, c) => some (shiftModel W (padKey n k) e.1 e.2, c)
  | none => none

theorem charSlot_eq_R {n : ℕ} {K : CertEmbedding α} {wit : Witnesses α} {W : CertWeight}
    {cfg : ModelConfig α} {pe : PiEnclosure α} {cache : List (CertKey × CertPoly α × α)}
    {k : CertKey} {r₁ r₂ : α} (h₁ : WitRadiusIs n K wit W cfg pe (K.normKey n k) r₁)
    (h₂ : WitRadiusIs n K wit W cfg pe ((K.normKey n k).map Neg.neg) r₂) :
    charSlot n K wit W cfg pe cache k = charSlotR n K wit W cache k r₁ r₂ := by
  unfold charSlot charSlotR charEntry charEntryR
  rw [charResolve_eq_R h₁, charResolve_eq_R h₂]
  -- the landed and memoized bodies' matchers are distinct auxiliary definitions
  rfl

/-! ### One-op segments with a memoized step -/

/-- The check of the one-op segment `j = [op]` whose step from the seed is `F m s` (the prefix,
liveness and result checks of the landed `segOk`). -/
def oneSegOk [DecidableEq α] (C : ComposeCkpt α) (ops : List SlpOp) (W : CertWeight) (j : ℕ)
    (op : SlpOp) (F : ComposeMeta α → SegSpec → Option (ComposeState α)) : Bool :=
  match C.segs[j]?, C.metas[j]? with
  | some s, some m =>
    opsBeq (s.ops ops) [op] && C.segPrefixOk ops j && s.live.contains m.len &&
      match F m s with
      | some st' => C.segResultOk W ops j st'
      | none => false
  | _, _ => false

theorem segOk_of_oneSegOk [DecidableEq α] {C : ComposeCkpt α} {n : ℕ} {ops : List SlpOp}
    {K : CertEmbedding α} {wit : Witnesses α} {W : CertWeight} {cfg : ModelConfig α}
    {pe : PiEnclosure α} {j : ℕ} {op : SlpOp}
    {F : ComposeMeta α → SegSpec → Option (ComposeState α)}
    (hop : ∀ s m, C.segs[j]? = some s → C.metas[j]? = some m →
      composeStep n K wit W cfg pe (ComposeState.seed W m C s.imports) op = F m s)
    (h : oneSegOk C ops W j op F = true) : C.segOk n ops K wit W cfg pe j = true := by
  unfold oneSegOk at h
  cases hs : C.segs[j]? with
  | none => rw [hs] at h; exact absurd h (by simp)
  | some s =>
  cases hm : C.metas[j]? with
  | none => rw [hs, hm] at h; exact absurd h (by simp)
  | some m =>
  rw [hs, hm] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hops, hpre⟩, hlive⟩, hres⟩ := h
  cases hF : F m s with
  | none => rw [hF] at hres; exact absurd hres (by simp)
  | some st' =>
  rw [hF] at hres
  refine ComposeCkpt.segOk_one_of hs hm (eq_of_opsBeq hops) hpre ?_ hres
  rw [shadowStep_of_live n K wit W cfg pe hlive, hop s m hs hm, hF]

/-- The step of a character slot with the radii given. -/
def charStepR (n : ℕ) (K : CertEmbedding α) (wit : Witnesses α) (W : CertWeight) (C : ComposeCkpt α)
    (k : CertKey) (r₁ r₂ : α) (m : ComposeMeta α) (s : SegSpec) : Option (ComposeState α) :=
  (charSlotR n K wit W (ComposeState.seed W m C s.imports).cache k r₁ r₂).map fun e =>
    { (ComposeState.seed W m C s.imports).pushSlot W e.1 with cache := e.2 }

theorem composeStep_char_R {n : ℕ} {K : CertEmbedding α} {wit : Witnesses α} {W : CertWeight}
    {cfg : ModelConfig α} {pe : PiEnclosure α} {C : ComposeCkpt α} {k : CertKey} {r₁ r₂ : α}
    (h₁ : WitRadiusIs n K wit W cfg pe (K.normKey n k) r₁)
    (h₂ : WitRadiusIs n K wit W cfg pe ((K.normKey n k).map Neg.neg) r₂) (s : SegSpec)
    (m : ComposeMeta α) :
    composeStep n K wit W cfg pe (ComposeState.seed W m C s.imports) (.char k) =
      charStepR n K wit W C k r₁ r₂ m s := by
  unfold charStepR
  show (match charSlot n K wit W cfg pe (ComposeState.seed W m C s.imports).cache k with
    | some (mo, c) => some { (ComposeState.seed W m C s.imports).pushSlot W mo with cache := c }
    | none => none) = _
  rw [charSlot_eq_R h₁ h₂]
  cases charSlotR n K wit W (ComposeState.seed W m C s.imports).cache k r₁ r₂ <;> rfl

/-- The step of a `sqrt` slot whose witness (found at the slot) has the radius `r`. -/
def sqrtStepR (wit : Witnesses α) (W : CertWeight) (C : ComposeCkpt α) (r : α)
    (m : ComposeMeta α) (s : SegSpec) : Option (ComposeState α) :=
  (wit.sqrtWit.find? (fun e => e.1 == m.len)).map fun e =>
    (ComposeState.seed W m C s.imports).pushSlot W ⟨0, e.2.poly, r⟩

theorem composeStep_sqrt_R {n : ℕ} {K : CertEmbedding α} {wit : Witnesses α} {W : CertWeight}
    {cfg : ModelConfig α} {pe : PiEnclosure α} {C : ComposeCkpt α} {a len : ℕ} {r : α}
    (hrad : ((wit.sqrtWit.find? (fun e => e.1 == len)).bind fun e =>
      sqrtWitnessRadius n W (cfg.forWitness 3 len) (CertModel.toDeg W pe 0 (C.slotPair W a).1)
        e.2) = some r)
    (s : SegSpec) (m : ComposeMeta α) (hlen : m.len = len) (ha : s.imports.contains a = true)
    (hal : a < m.len) :
    composeStep n K wit W cfg pe (ComposeState.seed W m C s.imports) (.sqrt a) =
      sqrtStepR wit W C r m s := by
  unfold sqrtStepR
  show (match wit.sqrtWit.find? (fun e => e.1 == (ComposeState.seed W m C s.imports).len) with
    | some (_, Q) =>
      match sqrtWitnessRadius n W (cfg.forWitness 3 (ComposeState.seed W m C s.imports).len)
          (CertModel.toDeg W pe 0 ((ComposeState.seed W m C s.imports).slot W a).1) Q with
      | some r => some ((ComposeState.seed W m C s.imports).pushSlot W ⟨0, Q.poly, r⟩)
      | none => none
    | none => none) = _
  rw [seed_slot_of_mem W m C ha hal]
  simp only [ComposeState.seed] at hrad ⊢
  subst hlen
  cases hf : wit.sqrtWit.find? (fun e => e.1 == m.len) with
  | none => rw [hf] at hrad; exact absurd hrad (by simp)
  | some e =>
    rw [hf, Option.bind_some] at hrad
    obtain ⟨i, Q⟩ := e
    dsimp only at hrad ⊢
    rw [hrad]
    rfl

/-- The step of an `inv` slot whose witness (the next one) has the radius `r`. -/
def invStepR (wit : Witnesses α) (W : CertWeight) (C : ComposeCkpt α) (a : ℕ) (r : α)
    (m : ComposeMeta α) (s : SegSpec) : Option (ComposeState α) :=
  wit.invWit[m.nInv]?.map fun Q =>
    { (ComposeState.seed W m C s.imports).pushSlot W ⟨-(C.slotPair W a).1.deg, Q, r⟩ with
      nInv := m.nInv + 1 }

theorem composeStep_inv_R {n : ℕ} {K : CertEmbedding α} {wit : Witnesses α} {W : CertWeight}
    {cfg : ModelConfig α} {pe : PiEnclosure α} {C : ComposeCkpt α} {a i : ℕ} {r : α}
    (hrad : (wit.invWit[i]?.bind fun Q =>
      invWitnessRadius n W (cfg.forWitness 2 i) (C.slotPair W a).1 Q) = some r)
    (s : SegSpec) (m : ComposeMeta α) (hi : m.nInv = i) (ha : s.imports.contains a = true)
    (hal : a < m.len) :
    composeStep n K wit W cfg pe (ComposeState.seed W m C s.imports) (.inv a) =
      invStepR wit W C a r m s := by
  unfold invStepR
  show (match wit.invWit[(ComposeState.seed W m C s.imports).nInv]? with
    | some Q =>
      match invWitnessRadius n W (cfg.forWitness 2 (ComposeState.seed W m C s.imports).nInv)
          ((ComposeState.seed W m C s.imports).slot W a).1 Q with
      | some r => some { (ComposeState.seed W m C s.imports).pushSlot W
          ⟨-((ComposeState.seed W m C s.imports).slot W a).1.deg, Q, r⟩ with
          nInv := (ComposeState.seed W m C s.imports).nInv + 1 }
      | none => none
    | none => none) = _
  rw [seed_slot_of_mem W m C ha hal]
  simp only [ComposeState.seed] at hrad ⊢
  subst hi
  cases hq : wit.invWit[m.nInv]? with
  | none => rw [hq] at hrad; exact absurd hrad (by simp)
  | some Q =>
    rw [hq, Option.bind_some] at hrad
    dsimp only
    rw [hrad]
    rfl

/-! ### Glue for the generated proofs -/

theorem forall_fin2 {P : Fin 2 → Prop} (h₀ : P 0) (h₁ : P 1) : ∀ j, P j := by
  intro j
  match j with
  | 0 => exact h₀
  | 1 => exact h₁

omit [CertArith α] in
/-- The character witness of `k` is `⟨P, h, o⟩` at position `c`, by a Boolean check. -/
theorem findKeyIdx_eq_of [DecidableEq α] {k : CertKey} {L : List (CertKey × ExpWitness α)} {c : ℕ}
    {P : CertPoly α} {h o : ℕ}
    (hk : ((findKeyIdx k L).map fun e => (e.1, e.2.poly.segBeq P && e.2.pinHalvings == h &&
      e.2.pinOrder == o)) = some (c, true)) :
    findKeyIdx k L = some (c, ⟨P, h, o⟩) := by
  cases hf : findKeyIdx k L with
  | none => rw [hf] at hk; exact absurd hk (by simp)
  | some e =>
    rw [hf] at hk
    obtain ⟨c', ⟨P', h', o'⟩⟩ := e
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true,
      beq_iff_eq] at hk
    obtain ⟨rfl, ⟨hP, rfl⟩, rfl⟩ := hk
    rw [CertPoly.eq_of_segBeq hP]

theorem sqrtRad_of_find {n : ℕ} {W : CertWeight} {cfg : ModelConfig α} {g : CertModel α}
    {wit : Witnesses α} {len : ℕ} {e : ℕ × SqrtWitness α} {r : α}
    (hf : wit.sqrtWit.find? (fun e => e.1 == len) = some e)
    (h : sqrtWitnessRadius n W cfg g e.2 = some r) :
    ((wit.sqrtWit.find? (fun e => e.1 == len)).bind fun e => sqrtWitnessRadius n W cfg g e.2) =
      some r := by
  rw [hf, Option.bind_some, h]

theorem invRad_of_get {n : ℕ} {W : CertWeight} {cfg : ModelConfig α} {b : CertModel α}
    {wit : Witnesses α} {i : ℕ} {Q : CertPoly α} {r : α} (hq : wit.invWit[i]? = some Q)
    (h : invWitnessRadius n W cfg b Q = some r) :
    (wit.invWit[i]?.bind fun Q => invWitnessRadius n W cfg b Q) = some r := by
  rw [hq, Option.bind_some, h]

/-- Facts on the seed of segment `j`: its length, its number of reciprocal witnesses, and an
imported earlier slot `a`. -/
def segFactsOk (C : ComposeCkpt α) (j len nInv a : ℕ) : Bool :=
  match C.segs[j]?, C.metas[j]? with
  | some s, some m =>
    decide (m.len = len) && decide (m.nInv = nInv) && s.imports.contains a && decide (a < m.len)
  | _, _ => false

omit [CertArith α] in
theorem segFacts {C : ComposeCkpt α} {j len nInv a : ℕ} (h : segFactsOk C j len nInv a = true)
    {s : SegSpec} {m : ComposeMeta α} (hs : C.segs[j]? = some s) (hm : C.metas[j]? = some m) :
    m.len = len ∧ m.nInv = nInv ∧ s.imports.contains a = true ∧ a < m.len := by
  unfold segFactsOk at h
  rw [hs, hm] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- The `sqrt` step for the landed `hop` of `segOk_of_oneSegOk`, from the radius and the seed facts. -/
theorem composeStep_sqrt_of {n : ℕ} {K : CertEmbedding α} {wit : Witnesses α} {W : CertWeight}
    {cfg : ModelConfig α} {pe : PiEnclosure α} {C : ComposeCkpt α} {j a len : ℕ} {r : α}
    (hrad : ((wit.sqrtWit.find? (fun e => e.1 == len)).bind fun e =>
      sqrtWitnessRadius n W (cfg.forWitness 3 len) (CertModel.toDeg W pe 0 (C.slotPair W a).1)
        e.2) = some r)
    {nInv : ℕ} (hf : segFactsOk C j len nInv a = true) :
    ∀ s m, C.segs[j]? = some s → C.metas[j]? = some m →
      composeStep n K wit W cfg pe (ComposeState.seed W m C s.imports) (.sqrt a) =
        sqrtStepR wit W C r m s := fun s m hs hm =>
  composeStep_sqrt_R hrad s m (segFacts hf hs hm).1 (segFacts hf hs hm).2.2.1
    (segFacts hf hs hm).2.2.2

/-- The `inv` step for the landed `hop` of `segOk_of_oneSegOk`, from the radius and the seed facts. -/
theorem composeStep_inv_of {n : ℕ} {K : CertEmbedding α} {wit : Witnesses α} {W : CertWeight}
    {cfg : ModelConfig α} {pe : PiEnclosure α} {C : ComposeCkpt α} {j a i len : ℕ} {r : α}
    (hrad : (wit.invWit[i]?.bind fun Q =>
      invWitnessRadius n W (cfg.forWitness 2 i) (C.slotPair W a).1 Q) = some r)
    (hf : segFactsOk C j len i a = true) :
    ∀ s m, C.segs[j]? = some s → C.metas[j]? = some m →
      composeStep n K wit W cfg pe (ComposeState.seed W m C s.imports) (.inv a) =
        invStepR wit W C a r m s := fun s m hs hm =>
  composeStep_inv_R hrad s m (segFacts hf hs hm).2.1 (segFacts hf hs hm).2.2.1
    (segFacts hf hs hm).2.2.2

end KAM.LG00Cert
