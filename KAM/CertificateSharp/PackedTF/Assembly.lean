/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.Pair
public import KAM.CertificateSharp.PackedTF.Fast

/-!
# Assembly pieces for a production cell (PREVIEW-PACKEDTF-1, K1 and K2)

* **Pinned candidates (K1).** `jCand` recomputes a candidate's packed norm wherever the node is
  read. `candPinOk` checks it once against a literal norm bound (one block per candidate), and
  every later block reads the literal node `candNode` (radius `0`, that bound):
  `candPinOk_sound`, `TFModel.candPin`.
* **Conjunct-by-conjunct assembly (K2).** `tfMulOk_of` builds one product's Boolean from its table
  checks, its coefficient blocks and its remainder block, and `pairCellOk_of` builds the cell's
  from its conjuncts. Each part is then decided in its own process, and only these lemmas
  assemble them. The parts should be stated at named constants (K3).
-/

@[expose] public noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Certificate KAM.Certificate.CertArith KAM.CertificateSharp.Packed

section Defs

variable {α : Type} [CertArith α] (W : CertWeight) (jb : JBook)

/-- A candidate node with its norm bound pinned (radius `0`). -/
def candNode (x : PC) (nb : α) : JNode α := ⟨false, 2 ^ jb.lb, jb.P, x, ofInt 0, nb⟩

/-- **The pin check of one candidate**: both parts pass `boxOk`, and the packed norm (balanced
table) is below the pinned bound. -/
def candPinOk (x : PC) (nb : α) : Bool :=
  boxOk jb.Lb jb.lb x.re && boxOk jb.Lb jb.lb x.im && ble (pnormB W jb.q jb.ln jb.Lb jb.P x) nb

end Defs

section Sound

variable {α : Type} [CertArith α] [LawfulCertArith α] {n : ℕ} {W : CertWeight} {jb : JBook}
  {d M : ℕ} {mons : ℕ → List ℕ}

/-- **A pinned candidate** encloses its own exact polynomial. -/
theorem candPinOk_sound {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    {x : PC} {nb : α} (h : candPinOk W jb x nb = true) :
    ∃ G : (Fin n → ℂ) → ℂ, JEnc n W jb (candNode jb x nb) (fun θ => G θ / 2 ^ jb.P) := by
  simp only [candPinOk, Bool.and_eq_true] at h
  obtain ⟨⟨hre, him⟩, hnb⟩ := h
  obtain ⟨G, -, hG⟩ := jCand_rep (α := α) hW B hre him
  refine ⟨G, PEnc.weaken hG le_rfl ?_⟩
  have := LawfulCertArith.ble_sound _ _ hnb
  rw [pnormB_eq] at this
  exact this

/-- **Pinned candidates** model their own Taylor polynomial exactly. -/
theorem TFModel.candPin {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    {x : ℕ → PC} {nb : ℕ → α} (hx : ∀ k < M, candPinOk W jb (x k) (nb k) = true) :
    ∃ φ : ℕ → (Fin n → ℂ) → ℂ, (∀ k < M, JEnc n W jb (candNode jb (x k) (nb k)) (φ k)) ∧
      TFRep n d W.rho M mons φ (val (ofInt 0 : α)) (tfPoly M mons φ) := by
  have h : ∀ k, ∃ G : (Fin n → ℂ) → ℂ, k < M → JEnc n W jb (candNode jb (x k) (nb k))
      (fun θ => G θ / 2 ^ jb.P) := by
    intro k
    by_cases hk : k < M
    · obtain ⟨G, hG⟩ := candPinOk_sound hW B (hx k hk)
      exact ⟨G, fun _ => hG⟩
    · exact ⟨fun _ => 0, fun h => absurd h hk⟩
  choose G hG using h
  exact ⟨fun k θ => G k θ / 2 ^ jb.P, fun k hk => hG k hk,
    fun θ _ u _ => by simp [LawfulCertArith.val_ofInt]⟩

end Sound

/-! ### Conjunct-by-conjunct assembly -/

section Assemble

variable {α : Type} [CertArith α] {n : ℕ} {W : CertWeight} {jb : JBook} {d : ℕ}

theorem all_range_of {p : ℕ → Bool} {M : ℕ} (h : ∀ k < M, p k = true) :
    (List.range M).all p = true := by
  simp only [List.all_eq_true, List.mem_range]
  exact h

/-- **One product from its parts.** -/
theorem tfMulOk_of {M : ℕ} {mons : ℕ → List ℕ} {pg : ℕ → List (ℕ × ℕ)} {tl : List (ℕ × ℕ)}
    {nA nB nC : ℕ → JNode α} {rA rB rC : α}
    (hpart : partOk M ((List.range M).flatMap pg ++ tl) = true) (hpg : pgOk d M mons pg = true)
    (hC : ∀ k < M, tfCoefOk n W jb ((pg k).map fun p => (nA p.1, nB p.2)) (nC k) = true)
    (hR : tfRadOk M tl ((List.range M).map nA) ((List.range M).map nB) rA rB rC = true) :
    tfMulOk n W jb d M mons pg tl nA nB nC rA rB rC = true := by
  simp only [tfMulOk, Bool.and_eq_true]
  exact ⟨⟨⟨hpart, hpg⟩, all_range_of hC⟩, hR⟩

/-- **The cell from its conjuncts.** -/
theorem pairCellOk_of {D : PairData α} (hbook : jBookOk n W jb = true) (hM : 0 < D.M)
    (h0 : monoDeg d (D.mons 0) = 0)
    (hm0 : tfMulOk n W jb d D.M D.mons (D.pg 0) (D.tl 0) D.dx D.dx D.dx2 D.rdx D.rdx D.rdx2 = true)
    (hm1 : tfMulOk n W jb d D.M D.mons (D.pg 1) (D.tl 1) D.dy D.dy D.dy2 D.rdy D.rdy D.rdy2 = true)
    (hm2 : tfMulOk n W jb d D.M D.mons (D.pg 2) (D.tl 2) D.px D.px D.px2 D.rpx D.rpx D.rpx2 = true)
    (hm3 : tfMulOk n W jb d D.M D.mons (D.pg 3) (D.tl 3) D.py D.py D.py2 D.rpy D.rpy D.rpy2 = true)
    (ha0 : ∀ k < D.M, tfAddOk n W jb (D.dx2 k) (D.dy2 k) (D.r2 k) = true)
    (ha1 : ∀ k < D.M, tfAddOk n W jb (D.px2 k) (D.py2 k) (D.kin k) = true)
    (hcand : ∀ k < D.M, (boxOk jb.Lb jb.lb (D.xS k).re && boxOk jb.Lb jb.lb (D.xS k).im &&
      boxOk jb.Lb jb.lb (D.xY k).re && boxOk jb.Lb jb.lb (D.xY k).im) = true)
    (hsA : tfAffZOk n W jb (-(D.cA * 2 ^ jb.P).num) false (D.r2 0) D.ra0 = true)
    (hdA : (D.cA * 2 ^ jb.P).den = 1)
    (hsS : tfAffZOk n W jb (-(D.cS * 2 ^ jb.P).num) false (D.nS W jb 0) D.sm0 = true)
    (hdS : (D.cS * 2 ^ jb.P).den = 1)
    (hm4 : tfMulOk n W jb d D.M D.mons (D.pg 4) (D.tl 4) (D.nS W jb) (D.nS W jb) D.ss (ofInt 0)
      (ofInt 0) D.rss = true)
    (hneg : ∀ k < D.M, tfAffZOk n W jb 0 true (D.r2 k) (D.mr2 k) = true)
    (he2 : ∀ k < D.M, tfAddOk n W jb (D.ss k) (D.mr2 k) (D.e2 k) = true)
    (hsq : tfSqrtOk D.M ((List.range D.M).map D.ra) D.rr2 ((List.range D.M).map (D.sm W jb))
      (ofInt 0) ((List.range D.M).map D.e2) D.re2 D.cA D.c1 D.cS D.s0 D.rs = true)
    (hm5 : tfMulOk n W jb d D.M D.mons (D.pg 5) (D.tl 5) (D.nS W jb) (D.nY W jb) D.sy D.rs (ofInt 0)
      D.rsy = true)
    (he1 : ∀ k < D.M,
      tfAffZOk n W jb (if k = 0 then 2 ^ jb.P else 0) true (D.sy k) (D.e1 k) = true)
    (hinv : tfInvOk D.M ((List.range D.M).map D.e1) D.rsy ((List.range D.M).map (D.nY W jb)) D.c
      D.ri = true)
    (hk1 : ∀ k < D.M, tfScaleZOk n W jb D.zh (D.kin k) (D.kh k) = true)
    (hk2 : ble (upMul (ofRatUp ((D.zh.natAbs : ℚ) / 2 ^ jb.P)) D.rkin) D.rkh = true)
    (hn1 : ∀ k < D.M, tfScaleZOk n W jb D.zn (D.nY W jb k) (D.ny k) = true)
    (hn2 : ble (upMul (ofRatUp ((D.zn.natAbs : ℚ) / 2 ^ jb.P)) D.ri) D.rny = true)
    (hf : ∀ k < D.M, tfAddOk n W jb (D.kh k) (D.ny k) (D.f k) = true)
    (hbd : tfBoundOk d D.M D.mons ((List.range D.M).map D.f) (upAdd D.rkh D.rny) D.s D.eta = true) :
    pairCellOk n W jb d D = true := by
  simp only [pairCellOk, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbook, hM⟩, h0⟩, hm0⟩, hm1⟩, hm2⟩, hm3⟩, all_range_of ha0⟩,
    all_range_of ha1⟩, all_range_of hcand⟩, hsA⟩, hdA⟩, hsS⟩, hdS⟩, hm4⟩, all_range_of hneg⟩,
    all_range_of he2⟩, hsq⟩, hm5⟩, all_range_of he1⟩, hinv⟩, all_range_of hk1⟩, hk2⟩,
    all_range_of hn1⟩, hn2⟩, all_range_of hf⟩, hbd⟩

end Assemble

/-! ### Cells given by an affine map (the region-fitted cover, HD11964-CELLS) -/

section CellMap

variable {α : Type} [CertArith α] [LawfulCertArith α] {n : ℕ} {W : CertWeight} {jb : JBook}
  {d M : ℕ} {mons : ℕ → List ℕ}

/-- The rational affine cell map `u ↦ c + M u` of a cover cell (`M` diagonal except an exact
rational `2 × 2` rotation block). The layer's models live in the cell variables `u`; the map enters
only the producer, which expands in `u`, and the cover lemma, which locates a point in a cell. -/
def cellMap (c : Fin d → ℚ) (Mx : Fin d → Fin d → ℚ) (u : Fin d → ℂ) : Fin d → ℂ :=
  fun i => (c i : ℂ) + ∑ j, (Mx i j : ℂ) * u j

/-- A real point of the cube `|u_j| ≤ s` lies in the polydisc `D(s)`. -/
theorem ofReal_mem_polyDisc {s : ℝ} {u : Fin d → ℝ} (hu : ∀ j, |u j| ≤ s) :
    (fun j => (u j : ℂ)) ∈ polyDisc d s :=
  fun j => by simpa [Complex.norm_real] using hu j

/-- **The per-cell bound through a cell map**: a model, in the cell variables, of `F` composed
with the cell map bounds `F` on the image of `D(s)`. -/
theorem TFModel.bound_of_cellMap {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) {d' : ℕ}
    {cell : (Fin d → ℂ) → (Fin d' → ℂ)} {N : ℕ → JNode α} {r : α}
    {F : (Fin n → ℂ) → (Fin d' → ℂ) → ℂ}
    (hf : TFModel n W jb d M mons N r (fun θ u => F θ (cell u))) {s η : ℚ}
    (h : tfBoundOk d M mons ((List.range M).map N) r s η = true) {θ : Fin n → ℂ}
    (hθ : θ ∈ complexStrip n W.rho) {x : Fin d' → ℂ} (hx : ∃ u ∈ polyDisc d s, cell u = x) :
    ‖F θ x‖ ≤ η := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact TFModel.bound hW hf h hθ hu

/-- The same at real points of a rational affine cell: `x = c + M u` with `|u_j| ≤ s`. -/
theorem TFModel.bound_of_cell {sw Nw : ℕ} (hW : checkWeight W sw Nw = true)
    {c : Fin d → ℚ} {Mx : Fin d → Fin d → ℚ} {N : ℕ → JNode α} {r : α}
    {F : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hf : TFModel n W jb d M mons N r (fun θ u => F θ (cellMap c Mx u))) {s η : ℚ}
    (h : tfBoundOk d M mons ((List.range M).map N) r s η = true) {θ : Fin n → ℂ}
    (hθ : θ ∈ complexStrip n W.rho) {u : Fin d → ℝ} (hu : ∀ j, |u j| ≤ s) :
    ‖F θ (cellMap c Mx (fun j => (u j : ℂ)))‖ ≤ η :=
  TFModel.bound_of_cellMap hW hf h hθ ⟨_, ofReal_mem_polyDisc hu, rfl⟩

end CellMap

end KAM.CertificateSharp.PackedTF
