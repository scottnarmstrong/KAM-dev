/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.Mono

/-!
# Taylor × Fourier blocks in the kernel

The kernel checks of the Taylor × Fourier layer. A model's coefficient `k` is a packed jet node
(`JNode`, `JEnc`) on the box of the book `jb` at the scale `2^P`; its global remainder is a
backend number. Every check is a separate block, so that a process holds only the nodes it reads:

* `tfCoefOk`: **one coefficient of a truncated product**: the packed products of the listed pairs,
  summed exactly on the window (scale `2^{2P}`), reduced once to the box at `2^P` (`jRedW`: the
  candidate is computed in the kernel and validated by `boxOk`, the residual's packed norm goes
  into the radius), compared with the exported node;
* `tfAddOk`, `tfScaleOk`: one coefficient of a sum, of a rational multiple;
* `tfRadOk`: the **remainder of a truncated product** from the coefficient bounds `nb + r` of the
  factors (scalars only);
* `tfInvOk`, `tfSqrtOk`: the residual witnesses, from the bounds of the residual models;
* `tfBoundOk`: the **per-cell bound** `sup |g| ≤ η` on `T_ρ × D(s)`.

`tfMul_sound` assembles one truncated product: the coefficient blocks and the remainder block give
the product's `TFRep` and the enclosures of its coefficients.
-/

@[expose] public noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Certificate KAM.Certificate.CertArith KAM.CertificateSharp.Packed

/-- The exact window sum of pair products: load, packed value, radius. -/
structure WSum (α : Type) where
  A : ℕ
  x : PC
  r : α

section Defs

variable {α : Type} [CertArith α] (n : ℕ) (W : CertWeight) (pe : PiEnclosure α)
  (cfg : ModelConfig α) (jb : JBook)

/-- The zero node (a default for lookups). -/
def jZero : JNode α := ⟨false, 0, 0, ⟨0, 0⟩, ofInt 0, ofInt 0⟩

/-- The node at index `k` of a list. -/
def nodeAt (l : List (JNode α)) (k : ℕ) : JNode α := l.getD k jZero

/-- The coefficient bound `nb + r` of a node. -/
def nodeBd (nd : JNode α) : α := upAdd nd.nb nd.r

/-- A box node at the scale `2^P`. -/
def boxP (nd : JNode α) : Bool := !nd.u && nd.e == jb.P

/-- The exact window sum `Σ a_t b_t` of the products of the pairs. -/
def tfPairSum : List (JNode α × JNode α) → WSum α
  | [] => ⟨0, ⟨0, 0⟩, ofInt 0⟩
  | p :: ps =>
    match tfPairSum ps with
    | ⟨A, x, r⟩ => ⟨mulLoad jb.Lb jb.Lb p.1.A p.2.A + A, pcAdd (pcMul p.1.x p.2.x) x,
        upAdd (pmulRad p.1.nb p.1.r p.2.nb p.2.r) r⟩

/-- **One coefficient of a truncated product**: the pairs' products summed on the window and
reduced once to the box at `2^P`, against the exported node. -/
def tfCoefOk (ps : List (JNode α × JNode α)) (out : JNode α) : Bool :=
  ps.all (fun p => boxP jb p.1 && boxP jb p.2) &&
    match tfPairSum jb ps with
    | ⟨A, x, r⟩ =>
      match jRedW n W jb A (2 * jb.P) x r jb.P with
      | some c => jExportOk c out
      | none => false

/-- **One coefficient of a sum**, its norm bound recomputed from the packed value (`jRenorm`: the
bound of a sum adds the bounds of its terms, which loses every cancellation). -/
def tfAddOk (a b out : JNode α) : Bool :=
  match (jAdd n jb a b).bind (jRenorm W jb) with
  | some c => jExportOk c out
  | none => false

/-- **One coefficient of the rational multiple `q a`** (the constant node, the product, the reduce
in place to `2^P`). -/
def tfScaleOk (q : ℚ) (a out : JNode α) : Bool :=
  boxP jb a &&
    match jConstQ n W pe cfg jb q with
    | some c =>
      match jMul n W jb c a jb.P with
      | some m =>
        match jRed n W jb m jb.P with
        | some o => jExportOk o out
        | none => false
      | none => false
    | none => false

/-- **One coefficient of `q ± a`** (a constant shift, `1 - a`, `-a`). -/
def tfAffOk (q : ℚ) (neg : Bool) (a out : JNode α) : Bool :=
  match jConstQ n W pe cfg jb q with
  | some c =>
    match jAdd n jb c (if neg then jNeg a else a) with
    | some o => jExportOk o out
    | none => false
  | none => false

/-- The dyadic constant `z / 2^P` as a node on the one-slot layout (radius `0`). -/
def jConstZ (z : ℤ) : JNode α :=
  ⟨true, z.natAbs, jb.P, pcUnit jb.LU0.width (zslot n jb.LU0) z, ofInt 0,
    ofRatUp ((z.natAbs : ℚ) / 2 ^ jb.P)⟩

/-- **One coefficient of the dyadic multiple `(z / 2^P) a`** (the product with the constant node,
then the reduce in place to `2^P`). -/
def tfScaleZOk (z : ℤ) (a out : JNode α) : Bool :=
  boxP jb a &&
    match jMul n W jb (jConstZ n jb z) a jb.P with
    | some m =>
      match jRed n W jb m jb.P with
      | some o => jExportOk o out
      | none => false
    | none => false

/-- **One coefficient of `z / 2^P ± a`** (norm bound recomputed, `jRenorm`). -/
def tfAffZOk (z : ℤ) (neg : Bool) (a out : JNode α) : Bool :=
  match (jAdd n jb (jConstZ n jb z) (if neg then jNeg a else a)).bind (jRenorm W jb) with
  | some o => jExportOk o out
  | none => false

/-- The remainder of a truncated product, upward, from the coefficient bounds `a`, `b` and the
remainders `r`, `s` of the factors. -/
def tfMulRadUp (M : ℕ) (tl : List (ℕ × ℕ)) (a b : List α) (r s : α) : α :=
  upAdd (upAdd (sumUp (fun p : ℕ × ℕ => upMul (a.getD p.1 (ofInt 0)) (b.getD p.2 (ofInt 0))) tl)
      (upMul (sumUp (fun i => a.getD i (ofInt 0)) (List.range M)) s))
    (upMul r (upAdd (sumUp (fun j => b.getD j (ofInt 0)) (List.range M)) s))

/-- **The remainder block of a truncated product** (scalars only). -/
def tfRadOk (M : ℕ) (tl : List (ℕ × ℕ)) (na nb : List (JNode α)) (r s out : α) : Bool :=
  ble (tfMulRadUp M tl (na.map nodeBd) (nb.map nodeBd) r s) out

/-- The sup bound of a model on `T_ρ × D(1)`: `Σ (nb + r) + r₀`. -/
def tfSup (M : ℕ) (nds : List (JNode α)) (r : α) : α :=
  upAdd (sumUp (fun k => nodeBd (nodeAt nds k)) (List.range M)) r

/-- **The `inv` witness**: the residual `1 - f y` (nodes `nE`, remainder `rE`) is below `c < 1`;
the remainder of `1/f` on the candidate `y` (nodes `nY`, radius `0`) is `Y δ / (1 - c)`. -/
def tfInvOk (M : ℕ) (nE : List (JNode α)) (rE : α) (nY : List (JNode α)) (c : ℚ) (out : α) :
    Bool :=
  decide (c < 1) && ble (tfSup M nE rE) (ofRatDown c) &&
    ble (upMul (upMul (tfSup M nY (ofInt 0)) (tfSup M nE rE)) (ofRatUp (1 / (1 - c)))) out

/-- **The `sqrt` witness**: `‖f - c_A‖ ≤ c₁ < c_A` (nodes `nA`), `‖y - c_S‖ + s₀ ≤ c_S`
(nodes `nS`), the residual `y² - f` (nodes `nE`); the remainder of `sqrt f` on `y` is `δ / s₀`. -/
def tfSqrtOk (M : ℕ) (nA : List (JNode α)) (rA : α) (nS : List (JNode α)) (rS : α)
    (nE : List (JNode α)) (rE : α) (cA c1 cS s0 : ℚ) (out : α) : Bool :=
  decide (c1 < cA) && decide (0 < s0) && ble (tfSup M nA rA) (ofRatDown c1) &&
    ble (upAdd (tfSup M nS rS) (ofRatUp s0)) (ofRatDown cS) &&
    ble (upMul (tfSup M nE rE) (ofRatUp (1 / s0))) out

/-- **The per-cell bound**: `Σ_k (nb_k + r_k) s^{|m_k|} + r₀ ≤ η` on `T_ρ × D(s)`. -/
def tfBoundOk (d M : ℕ) (mons : ℕ → List ℕ) (nds : List (JNode α)) (r : α) (s η : ℚ) : Bool :=
  decide (0 ≤ s) && decide (s ≤ 1) &&
    ble (upAdd (sumUp (fun k => upMul (nodeBd (nodeAt nds k)) (ofRatUp (s ^ monoDeg d (mons k))))
      (List.range M)) r) (ofRatDown η)

end Defs

/-! ### Soundness -/

section Sound

variable {α : Type} [CertArith α] [LawfulCertArith α] {n : ℕ} {W : CertWeight}
  {pe : PiEnclosure α} {cfg : ModelConfig α} {jb : JBook}

theorem zero_mem_strip {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) :
    (0 : Fin n → ℂ) ∈ complexStrip n W.rho := fun i => by
  simpa using CertWeight.rho_pos hW

/-- A node's coefficient bound bounds its function on the strip. -/
theorem JEnc.norm_le_bd {nd : JNode α} {f : (Fin n → ℂ) → ℂ} (h : JEnc n W jb nd f)
    {θ : Fin n → ℂ} (hθ : θ ∈ complexStrip n W.rho) : ‖f θ‖ ≤ val (nodeBd nd) := by
  obtain ⟨F, -, hb⟩ := h
  obtain ⟨h1, h2⟩ := hb θ hθ
  have := norm_add_le (f θ - F θ / 2 ^ nd.e) (F θ / 2 ^ nd.e)
  rw [sub_add_cancel] at this
  have h3 := LawfulCertArith.upAdd_ge nd.nb nd.r
  unfold nodeBd
  linarith

theorem JEnc.bd_nonneg {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) {nd : JNode α}
    {f : (Fin n → ℂ) → ℂ} (h : JEnc n W jb nd f) : 0 ≤ val (nodeBd nd) :=
  (norm_nonneg _).trans (JEnc.norm_le_bd h (zero_mem_strip hW))

omit [LawfulCertArith α] in
theorem JEnc.r_nonneg {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) {nd : JNode α}
    {f : (Fin n → ℂ) → ℂ} (h : JEnc n W jb nd f) : 0 ≤ val nd.r :=
  (PEnc.nonneg h (zero_mem_strip hW)).1

omit [LawfulCertArith α] in
theorem tfPairSum_cons (p : JNode α × JNode α) (ps : List (JNode α × JNode α)) :
    tfPairSum jb (p :: ps) = ⟨mulLoad jb.Lb jb.Lb p.1.A p.2.A + (tfPairSum jb ps).A,
      pcAdd (pcMul p.1.x p.2.x) (tfPairSum jb ps).x,
      upAdd (pmulRad p.1.nb p.1.r p.2.nb p.2.r) (tfPairSum jb ps).r⟩ := rfl

/-- The window sum of the pair products is a packed model of `Σ f_t g_t` at `2^{2P}`. -/
theorem tfPairSum_enc (B : JBookFacts n W jb) :
    ∀ {ps : List (JNode α × JNode α)} {fg : List (((Fin n → ℂ) → ℂ) × ((Fin n → ℂ) → ℂ))},
      ps.all (fun p => boxP jb p.1 && boxP jb p.2) = true →
      List.Forall₂ (fun p q => JEnc n W jb p.1 q.1 ∧ JEnc n W jb p.2 q.2) ps fg →
      ∃ nb : α, PEnc jb.Lw (tfPairSum jb ps).A (2 * jb.P) (tfPairSum jb ps).x
        (tfPairSum jb ps).r nb n W.rho (fun θ => (fg.map fun q => q.1 θ * q.2 θ).sum)
  | [], [], _, List.Forall₂.nil => by
    refine ⟨ofInt 0, fun _ => 0, PCRep.zero jb.Lw n, fun θ _ => ?_⟩
    simp [tfPairSum, LawfulCertArith.val_ofInt]
  | p :: ps, q :: qs, hall, List.Forall₂.cons hpq hrest => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨⟨hb1, hb2⟩, hall'⟩ := hall
    obtain ⟨nb', ih⟩ := tfPairSum_enc B hall' hrest
    simp only [boxP, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb1 hb2
    have h1 : PEnc jb.Lb p.1.A jb.P p.1.x p.1.r p.1.nb n W.rho q.1 := by
      have := hpq.1
      unfold JEnc jLay at this
      rw [hb1.1, hb1.2] at this
      simpa using this
    have h2 : PEnc jb.Lb p.2.A jb.P p.2.x p.2.r p.2.nb n W.rho q.2 := by
      have := hpq.2
      unfold JEnc jLay at this
      rw [hb2.1, hb2.2] at this
      simpa using this
    have hm := PEnc.mul B.cbb B.wb B.wb h1 h2
    rw [B.ebb, ← two_mul] at hm
    have hadd := hm.add ih
    rw [tfPairSum_cons]
    exact ⟨_, hadd.congr fun θ _ => by simp⟩

/-- **One coefficient of a truncated product.** -/
theorem tfCoefOk_sound {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    {ps : List (JNode α × JNode α)} {fg : List (((Fin n → ℂ) → ℂ) × ((Fin n → ℂ) → ℂ))}
    (h2 : List.Forall₂ (fun p q => JEnc n W jb p.1 q.1 ∧ JEnc n W jb p.2 q.2) ps fg)
    {out : JNode α} (h : tfCoefOk n W jb ps out = true) :
    JEnc n W jb out (fun θ => (fg.map fun q => q.1 θ * q.2 θ).sum) := by
  unfold tfCoefOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hall, h⟩ := h
  obtain ⟨nb, hx⟩ := tfPairSum_enc B hall h2
  rcases hS : tfPairSum jb ps with ⟨A, x, r⟩
  rw [hS] at h hx
  simp only at h hx
  split at h
  · rename_i c hc
    exact jExportOk_enc (jRedW_sound hW B hx hc) h
  · exact absurd h (by simp)

/-- **One coefficient of a sum.** -/
theorem tfAddOk_sound {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    {a b out : JNode α} {f g : (Fin n → ℂ) → ℂ} (ha : JEnc n W jb a f) (hb : JEnc n W jb b g)
    (h : tfAddOk n W jb a b out = true) : JEnc n W jb out (fun θ => f θ + g θ) := by
  unfold tfAddOk at h
  split at h
  · rename_i c hc
    obtain ⟨c0, hc0, hc1⟩ := Option.bind_eq_some_iff.mp hc
    exact jExportOk_enc (jRenorm_sound hW B (jAdd_sound B ha hb hc0) hc1) h
  · exact absurd h (by simp)

/-- **One coefficient of a rational multiple.** -/
theorem tfScaleOk_sound {sw Nw : ℕ} (hW : checkWeight W sw Nw = true)
    (hpe : checkPiEnclosure pe = true) (B : JBookFacts n W jb) {q : ℚ} {a out : JNode α}
    {f : (Fin n → ℂ) → ℂ} (ha : JEnc n W jb a f) (h : tfScaleOk n W pe cfg jb q a out = true) :
    JEnc n W jb out (fun θ => (q : ℂ) * f θ) := by
  unfold tfScaleOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · rename_i c hc
    split at h
    · rename_i m hm
      split at h
      · rename_i o ho
        exact jExportOk_enc (jRed_sound hW B (jMul_sound hW B (jConstQ_sound hW hpe B hc) ha hm)
          ho) h
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- **One coefficient of `q ± a`.** -/
theorem tfAffOk_sound {sw Nw : ℕ} (hW : checkWeight W sw Nw = true)
    (hpe : checkPiEnclosure pe = true) (B : JBookFacts n W jb) {q : ℚ} {neg : Bool}
    {a out : JNode α} {f : (Fin n → ℂ) → ℂ} (ha : JEnc n W jb a f)
    (h : tfAffOk n W pe cfg jb q neg a out = true) :
    JEnc n W jb out (fun θ => (q : ℂ) + (if neg then -f θ else f θ)) := by
  unfold tfAffOk at h
  split at h
  · rename_i c hc
    split at h
    · rename_i o ho
      have hc' := jConstQ_sound hW hpe B hc
      cases neg
      · exact jExportOk_enc (jAdd_sound B hc' ha ho) h
      · exact jExportOk_enc (jAdd_sound B hc' (jNeg_sound ha) ho) h
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- The dyadic constant node encloses its constant. -/
theorem jConstZ_sound (B : JBookFacts n W jb) (z : ℤ) :
    JEnc n W jb (jConstZ n jb z : JNode α) (fun _ => (z : ℂ) / 2 ^ jb.P) := by
  refine ⟨fun _ => (z : ℂ), ?_, fun θ _ => ⟨?_, ?_⟩⟩
  · simpa [jConstZ, jLay] using PCRep.unit (n := n) B.w0 B.s0 z
  · simp [jConstZ, LawfulCertArith.val_ofInt]
  · refine le_trans ?_ (LawfulCertArith.ofRatUp_ge _)
    rw [norm_div, norm_pow, Complex.norm_ofNat, Complex.norm_intCast]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]
    rfl

/-- **One coefficient of a dyadic multiple.** -/
theorem tfScaleZOk_sound {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    {z : ℤ} {a out : JNode α} {f : (Fin n → ℂ) → ℂ} (ha : JEnc n W jb a f)
    (h : tfScaleZOk n W jb z a out = true) :
    JEnc n W jb out (fun θ => (z : ℂ) / 2 ^ jb.P * f θ) := by
  unfold tfScaleZOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · rename_i m hm
    split at h
    · rename_i o ho
      exact jExportOk_enc (jRed_sound hW B (jMul_sound hW B (jConstZ_sound B z) ha hm) ho) h
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- **One coefficient of `z / 2^P ± a`.** -/
theorem tfAffZOk_sound {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    {z : ℤ} {neg : Bool} {a out : JNode α} {f : (Fin n → ℂ) → ℂ} (ha : JEnc n W jb a f)
    (h : tfAffZOk n W jb z neg a out = true) :
    JEnc n W jb out (fun θ => (z : ℂ) / 2 ^ jb.P + (if neg then -f θ else f θ)) := by
  unfold tfAffZOk at h
  split at h
  · rename_i o ho
    obtain ⟨c0, hc0, hc1⟩ := Option.bind_eq_some_iff.mp ho
    cases neg
    · exact jExportOk_enc (jRenorm_sound hW B (jAdd_sound B (jConstZ_sound B z) ha hc0) hc1) h
    · exact jExportOk_enc (jRenorm_sound hW B (jAdd_sound B (jConstZ_sound B z) (jNeg_sound ha)
        hc0) hc1) h
  · exact absurd h (by simp)

omit [LawfulCertArith α] in
/-- The list of coefficient bounds of nodes. -/
theorem getD_map_nodeBd {M : ℕ} (nds : ℕ → JNode α) {i : ℕ} (hi : i < M) :
    (((List.range M).map nds).map nodeBd).getD i (ofInt 0) = nodeBd (nds i) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem sumUp_range_ge {M : ℕ} (g : ℕ → α) :
    ∑ i ∈ Finset.range M, val (g i) ≤ val (sumUp g (List.range M)) := by
  rw [← list_sum_map_range_eq]
  exact sumUp_ge _ _

/-- **The upward remainder of a truncated product** dominates the exact one. -/
theorem tfMulRadUp_ge {M : ℕ} {tl : List (ℕ × ℕ)} (htl : ∀ p ∈ tl, p.1 < M ∧ p.2 < M)
    {a b : List α} (ha : ∀ i < M, 0 ≤ val (a.getD i (ofInt 0)))
    (hb : ∀ j < M, 0 ≤ val (b.getD j (ofInt 0))) {r s : α} (hr : 0 ≤ val r) (hs : 0 ≤ val s) :
    tfMulRad M tl (fun i => val (a.getD i (ofInt 0))) (fun j => val (b.getD j (ofInt 0)))
      (val r) (val s) ≤ val (tfMulRadUp M tl a b r s) := by
  unfold tfMulRad tfMulRadUp
  have hA := sumUp_range_ge (M := M) (fun i => a.getD i (ofInt 0))
  have hB := sumUp_range_ge (M := M) (fun j => b.getD j (ofInt 0))
  have hA0 : 0 ≤ ∑ i ∈ Finset.range M, val (a.getD i (ofInt 0)) :=
    Finset.sum_nonneg fun i hi => ha i (Finset.mem_range.mp hi)
  have hB0 : 0 ≤ ∑ j ∈ Finset.range M, val (b.getD j (ofInt 0)) :=
    Finset.sum_nonneg fun j hj => hb j (Finset.mem_range.mp hj)
  have htlb : (tl.map fun p => val (a.getD p.1 (ofInt 0)) * val (b.getD p.2 (ofInt 0))).sum ≤
      val (sumUp (fun p : ℕ × ℕ => upMul (a.getD p.1 (ofInt 0)) (b.getD p.2 (ofInt 0))) tl) := by
    refine le_trans (List.sum_le_sum fun p hp => ?_) (sumUp_ge _ _)
    exact LawfulCertArith.upMul_ge _ _ (ha _ (htl p hp).1) (hb _ (htl p hp).2)
  have hm1 := LawfulCertArith.upMul_ge (sumUp (fun i => a.getD i (ofInt 0)) (List.range M)) s
    (hA0.trans hA) hs
  have hBs := LawfulCertArith.upAdd_ge (sumUp (fun j => b.getD j (ofInt 0)) (List.range M)) s
  have hm2 := LawfulCertArith.upMul_ge r
    (upAdd (sumUp (fun j => b.getD j (ofInt 0)) (List.range M)) s) hr (by linarith)
  have ha1 := LawfulCertArith.upAdd_ge
    (sumUp (fun p : ℕ × ℕ => upMul (a.getD p.1 (ofInt 0)) (b.getD p.2 (ofInt 0))) tl)
    (upMul (sumUp (fun i => a.getD i (ofInt 0)) (List.range M)) s)
  have ha2 := LawfulCertArith.upAdd_ge
    (upAdd (sumUp (fun p : ℕ × ℕ => upMul (a.getD p.1 (ofInt 0)) (b.getD p.2 (ofInt 0))) tl)
      (upMul (sumUp (fun i => a.getD i (ofInt 0)) (List.range M)) s))
    (upMul r (upAdd (sumUp (fun j => b.getD j (ofInt 0)) (List.range M)) s))
  have e1 : (∑ i ∈ Finset.range M, val (a.getD i (ofInt 0))) * val s ≤
      val (sumUp (fun i => a.getD i (ofInt 0)) (List.range M)) * val s :=
    mul_le_mul_of_nonneg_right hA hs
  have e2 : val r * ((∑ j ∈ Finset.range M, val (b.getD j (ofInt 0))) + val s) ≤
      val r * val (upAdd (sumUp (fun j => b.getD j (ofInt 0)) (List.range M)) s) :=
    mul_le_mul_of_nonneg_left (by linarith) hr
  linarith

/-- **One truncated product**: the coefficient blocks of every output and the remainder block give
the enclosures of the product's coefficients and its `TFRep`. -/
theorem tfMul_sound {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    {d M : ℕ} {mons : ℕ → List ℕ} {pg : ℕ → List (ℕ × ℕ)} {tl : List (ℕ × ℕ)}
    (hpart : partOk M ((List.range M).flatMap pg ++ tl) = true) (hpg : pgOk d M mons pg = true)
    {nA nB nC : ℕ → JNode α} {φ ψ : ℕ → (Fin n → ℂ) → ℂ} {rA rB rC : α}
    {f g : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hA : ∀ i < M, JEnc n W jb (nA i) (φ i)) (hB : ∀ j < M, JEnc n W jb (nB j) (ψ j))
    (hf : TFRep n d W.rho M mons φ (val rA) f) (hg : TFRep n d W.rho M mons ψ (val rB) g)
    (hC : ∀ k < M, tfCoefOk n W jb ((pg k).map fun p => (nA p.1, nB p.2)) (nC k) = true)
    (hR : tfRadOk M tl ((List.range M).map nA) ((List.range M).map nB) rA rB rC = true) :
    (∀ k < M, JEnc n W jb (nC k) (tfMulCoef pg φ ψ k)) ∧
      TFRep n d W.rho M mons (tfMulCoef pg φ ψ) (val rC) (fun θ u => f θ u * g θ u) := by
  have hmem : ∀ k < M, ∀ p ∈ pg k, p.1 < M ∧ p.2 < M := fun k hk p hp =>
    partOk_mem hpart (List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hp⟩))
  refine ⟨fun k hk => ?_, ?_⟩
  · have h2 : List.Forall₂ (fun p q => JEnc n W jb p.1 q.1 ∧ JEnc n W jb p.2 q.2)
        ((pg k).map fun p => (nA p.1, nB p.2)) ((pg k).map fun p => (φ p.1, ψ p.2)) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine List.forall₂_same.mpr fun p hp => ⟨hA _ (hmem k hk p hp).1, hB _ (hmem k hk p hp).2⟩
    have := tfCoefOk_sound hW B h2 (hC k hk)
    refine PEnc.congr this fun θ _ => ?_
    simp only [tfMulCoef, List.map_map]
    rfl
  · have ha : CoefBd n W.rho M φ (fun i => val (((List.range M).map nA).map nodeBd |>.getD i
        (ofInt 0))) := fun i hi θ hθ => by
      show _ ≤ val ((((List.range M).map nA).map nodeBd).getD i (ofInt 0))
      rw [getD_map_nodeBd nA hi]
      exact JEnc.norm_le_bd (hA i hi) hθ
    have hb : CoefBd n W.rho M ψ (fun j => val (((List.range M).map nB).map nodeBd |>.getD j
        (ofInt 0))) := fun j hj θ hθ => by
      show _ ≤ val ((((List.range M).map nB).map nodeBd).getD j (ofInt 0))
      rw [getD_map_nodeBd nB hj]
      exact JEnc.norm_le_bd (hB j hj) hθ
    have hT := TFRep.mul hpart hpg hf hg ha hb
    have hu0 : (0 : Fin d → ℂ) ∈ polyDisc d 1 := fun j => by simp
    have hr0 : 0 ≤ val rA := (norm_nonneg _).trans (hf 0 (zero_mem_strip hW) 0 hu0)
    have hs0 : 0 ≤ val rB := (norm_nonneg _).trans (hg 0 (zero_mem_strip hW) 0 hu0)
    refine hT.mono_rad ((tfMulRadUp_ge (fun p hp => partOk_mem hpart (List.mem_append_right _ hp))
      (fun i hi => ?_) (fun j hj => ?_) hr0 hs0).trans (LawfulCertArith.ble_sound _ _ hR))
    · rw [getD_map_nodeBd nA hi]
      exact JEnc.bd_nonneg hW (hA i hi)
    · rw [getD_map_nodeBd nB hj]
      exact JEnc.bd_nonneg hW (hB j hj)

/-- The sup bound of a model from its coefficient nodes. -/
theorem tfSup_ge {d M : ℕ} {mons : ℕ → List ℕ}
    {nds : List (JNode α)} {φ : ℕ → (Fin n → ℂ) → ℂ} {r : α}
    {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (hT : TFRep n d W.rho M mons φ (val r) f)
    (hN : ∀ k < M, JEnc n W jb (nodeAt nds k) (φ k)) {θ : Fin n → ℂ}
    (hθ : θ ∈ complexStrip n W.rho) {u : Fin d → ℂ} (hu : u ∈ polyDisc d 1) :
    ‖f θ u‖ ≤ val (tfSup M nds r) := by
  have hb : CoefBd n W.rho M φ (fun k => val (nodeBd (nodeAt nds k))) :=
    fun k hk θ hθ => JEnc.norm_le_bd (hN k hk) hθ
  have h := hT.norm_le hb zero_le_one le_rfl hθ hu
  simp only [one_pow, mul_one] at h
  have h1 := sumUp_range_ge (M := M) (fun k => nodeBd (nodeAt nds k))
  have h2 := LawfulCertArith.upAdd_ge (sumUp (fun k => nodeBd (nodeAt nds k)) (List.range M)) r
  unfold tfSup
  linarith

/-- **The `inv` witness.** -/
theorem tfInvOk_sound {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) {d M : ℕ}
    {mons : ℕ → List ℕ} {nE nY : List (JNode α)} {φE φY : ℕ → (Fin n → ℂ) → ℂ} {rE out : α}
    {c : ℚ} {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hE : TFRep n d W.rho M mons φE (val rE) (fun θ u => 1 - f θ u * tfPoly M mons φY θ u))
    (hNE : ∀ k < M, JEnc n W jb (nodeAt nE k) (φE k))
    (hNY : ∀ k < M, JEnc n W jb (nodeAt nY k) (φY k))
    (h : tfInvOk M nE rE nY c out = true) :
    TFRep n d W.rho M mons φY (val out) (fun θ u => (f θ u)⁻¹) := by
  simp only [tfInvOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hδ⟩, hout⟩ := h
  have hY0 : TFRep n d W.rho M mons φY (val (ofInt 0 : α)) (tfPoly M mons φY) :=
    fun θ _ u _ => by simp [LawfulCertArith.val_ofInt]
  have hδc : val (tfSup M nE rE) ≤ (c : ℝ) :=
    (LawfulCertArith.ble_sound _ _ hδ).trans (LawfulCertArith.ofRatDown_le _)
  have hc' : (c : ℝ) < 1 := by exact_mod_cast hc
  have hT := TFRep.inv (Y := val (tfSup M nY (ofInt 0)))
    (fun θ hθ u hu => tfSup_ge hE hNE hθ hu) hδc hc'
    (fun θ hθ u hu => tfSup_ge hY0 hNY hθ hu)
  refine hT.mono_rad ?_
  have hY0' : 0 ≤ val (tfSup M nY (ofInt 0) : α) :=
    (norm_nonneg _).trans (tfSup_ge hY0 hNY (zero_mem_strip hW) (u := 0) fun j => by simp)
  have hE0 : 0 ≤ val (tfSup M nE rE) :=
    (norm_nonneg _).trans (tfSup_ge hE hNE (zero_mem_strip hW) (u := 0) fun j => by simp)
  have hpos : (0 : ℝ) < 1 - c := by linarith
  have m1 := LawfulCertArith.upMul_ge _ _ hY0' hE0
  have hq := LawfulCertArith.ofRatUp_ge (α := α) (1 / (1 - c))
  have hq0 : (0 : ℝ) ≤ ((1 / (1 - c) : ℚ) : ℝ) := by
    push_cast
    exact (one_div_pos.mpr hpos).le
  have m2 := LawfulCertArith.upMul_ge _ _ (mul_nonneg hY0' hE0 |>.trans m1) (hq0.trans hq)
  have hle := LawfulCertArith.ble_sound _ _ hout
  rw [show val (tfSup M nY (ofInt 0)) * val (tfSup M nE rE) / (1 - (c : ℝ)) =
    val (tfSup M nY (ofInt 0)) * val (tfSup M nE rE) * (1 / (1 - (c : ℝ))) by ring]
  push_cast at hq
  calc val (tfSup M nY (ofInt 0)) * val (tfSup M nE rE) * (1 / (1 - (c : ℝ)))
      ≤ val (upMul (tfSup M nY (ofInt 0)) (tfSup M nE rE)) * val (ofRatUp (1 / (1 - c)) : α) :=
        mul_le_mul m1 hq (one_div_pos.mpr hpos).le ((mul_nonneg hY0' hE0).trans m1)
    _ ≤ val out := m2.trans hle

/-- **The `sqrt` witness.** -/
theorem tfSqrtOk_sound {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) {d M : ℕ}
    {mons : ℕ → List ℕ} {nA nS nE : List (JNode α)} {φA φS φE φY : ℕ → (Fin n → ℂ) → ℂ}
    {rA rS rE out : α} {cA c1 cS s0 : ℚ} {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hAT : TFRep n d W.rho M mons φA (val rA) (fun θ u => f θ u - (cA : ℂ)))
    (hNA : ∀ k < M, JEnc n W jb (nodeAt nA k) (φA k))
    (hST : TFRep n d W.rho M mons φS (val rS) (fun θ u => tfPoly M mons φY θ u - (cS : ℂ)))
    (hNS : ∀ k < M, JEnc n W jb (nodeAt nS k) (φS k))
    (hET : TFRep n d W.rho M mons φE (val rE) (fun θ u => tfPoly M mons φY θ u ^ 2 - f θ u))
    (hNE : ∀ k < M, JEnc n W jb (nodeAt nE k) (φE k))
    (h : tfSqrtOk M nA rA nS rS nE rE cA c1 cS s0 out = true) :
    TFRep n d W.rho M mons φY (val out) (fun θ u => sqrtE (f θ u)) := by
  simp only [tfSqrtOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hcA, hs0⟩, hA⟩, hS⟩, hout⟩ := h
  have hcA' : (c1 : ℝ) < cA := by exact_mod_cast hcA
  have hs0' : (0 : ℝ) < s0 := by exact_mod_cast hs0
  have hA' : val (tfSup M nA rA) ≤ (c1 : ℝ) :=
    (LawfulCertArith.ble_sound _ _ hA).trans (LawfulCertArith.ofRatDown_le _)
  have hS' : val (tfSup M nS rS) + s0 ≤ (cS : ℝ) := by
    have h1 := (LawfulCertArith.ble_sound _ _ hS).trans (LawfulCertArith.ofRatDown_le _)
    have h2 := LawfulCertArith.upAdd_ge (tfSup M nS rS) (ofRatUp s0 : α)
    have h3 := LawfulCertArith.ofRatUp_ge (α := α) s0
    linarith
  have hT := TFRep.sqrt (δ := val (tfSup M nE rE)) (s0 := s0)
    (fun θ hθ u hu => by
      have h1 := tfSup_ge hAT hNA hθ hu
      refine re_pos_of_norm_sub_lt (c := cA) ?_
      have : f θ u - ((cA : ℝ) : ℂ) = f θ u - (cA : ℂ) := by push_cast; ring
      rw [this]
      linarith)
    (fun θ hθ u hu => by
      have h1 := tfSup_ge hST hNS hθ hu
      refine re_ge_of_norm_sub_le (c := cS) ?_
      have : tfPoly M mons φY θ u - ((cS : ℝ) : ℂ) = tfPoly M mons φY θ u - (cS : ℂ) := by
        push_cast; ring
      rw [this]
      linarith)
    hs0' (fun θ hθ u hu => tfSup_ge hET hNE hθ hu)
  refine hT.mono_rad ?_
  have hE0 : 0 ≤ val (tfSup M nE rE) :=
    (norm_nonneg _).trans (tfSup_ge hET hNE (zero_mem_strip hW) (u := 0) fun j => by simp)
  have hq := LawfulCertArith.ofRatUp_ge (α := α) (1 / s0)
  have hq0 : (0 : ℝ) ≤ ((1 / s0 : ℚ) : ℝ) := by
    push_cast
    exact (one_div_pos.mpr hs0').le
  have m := LawfulCertArith.upMul_ge _ _ hE0 (hq0.trans hq)
  have hle := LawfulCertArith.ble_sound _ _ hout
  push_cast at hq
  rw [div_eq_mul_one_div]
  calc val (tfSup M nE rE) * (1 / (s0 : ℝ)) ≤ val (tfSup M nE rE) * val (ofRatUp (1 / s0) : α) :=
        mul_le_mul_of_nonneg_left hq hE0
    _ ≤ val out := m.trans hle

/-- **The per-cell bound**: `sup |f| ≤ η` on `T_ρ × D(s)`. -/
theorem tfBoundOk_sound {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) {d M : ℕ}
    {mons : ℕ → List ℕ} {nds : List (JNode α)} {φ : ℕ → (Fin n → ℂ) → ℂ} {r : α}
    {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (hT : TFRep n d W.rho M mons φ (val r) f)
    (hN : ∀ k < M, JEnc n W jb (nodeAt nds k) (φ k)) {s η : ℚ}
    (h : tfBoundOk d M mons nds r s η = true) {θ : Fin n → ℂ} (hθ : θ ∈ complexStrip n W.rho)
    {u : Fin d → ℂ} (hu : u ∈ polyDisc d s) : ‖f θ u‖ ≤ η := by
  simp only [tfBoundOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hs0, hs1⟩, hle⟩ := h
  have hs0' : (0 : ℝ) ≤ s := by exact_mod_cast hs0
  have hs1' : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hb : CoefBd n W.rho M φ (fun k => val (nodeBd (nodeAt nds k))) :=
    fun k hk θ hθ => JEnc.norm_le_bd (hN k hk) hθ
  have h1 := hT.norm_le hb hs0' hs1' hθ hu
  have hterm : ∀ k ∈ Finset.range M, val (nodeBd (nodeAt nds k)) * (s : ℝ) ^ monoDeg d (mons k) ≤
      val (upMul (nodeBd (nodeAt nds k)) (ofRatUp (s ^ monoDeg d (mons k)) : α)) := by
    intro k hk
    have ha0 := JEnc.bd_nonneg hW (hN k (Finset.mem_range.mp hk))
    have hq := LawfulCertArith.ofRatUp_ge (α := α) (s ^ monoDeg d (mons k))
    have hq0 : (0 : ℝ) ≤ ((s ^ monoDeg d (mons k) : ℚ) : ℝ) := by
      push_cast
      exact pow_nonneg hs0' _
    refine le_trans ?_ (LawfulCertArith.upMul_ge _ _ ha0 (hq0.trans hq))
    push_cast at hq
    exact mul_le_mul_of_nonneg_left hq ha0
  have h2 := (Finset.sum_le_sum hterm).trans (sumUp_range_ge (M := M)
    (fun k => upMul (nodeBd (nodeAt nds k)) (ofRatUp (s ^ monoDeg d (mons k)))))
  have h3 := LawfulCertArith.upAdd_ge
    (sumUp (fun k => upMul (nodeBd (nodeAt nds k)) (ofRatUp (s ^ monoDeg d (mons k)) : α))
      (List.range M)) r
  have h4 := (LawfulCertArith.ble_sound _ _ hle).trans (LawfulCertArith.ofRatDown_le (α := α) η)
  linarith

end Sound

end KAM.CertificateSharp.PackedTF
