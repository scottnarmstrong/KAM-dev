/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.Pair
public import KAM.CertificateSharp.PackedTF.Assembly

/-!
# The cell check of the pair function with pinned candidates (PREVIEW-PACKEDTF-1 K1)

`pairCellOk` (`Pair.lean`) takes the candidates `S`, `Y` as `jCand` nodes, whose norm bound is the
packed weighted norm recomputed wherever a node is read: in the production assembly every remainder
block of a candidate product recomputes `2M` packed norms in the kernel (measured: minutes per block
on a small cell). Here each candidate carries a pinned norm bound `nbS k`, `nbY k`, checked once
(`candPinOk`, `Assembly.lean`), and every other block reads the pinned node `candNode`:

* `PairPin`: `PairData` and the pinned bounds; `pairPinOk`, the same program as `pairCellOk`;
* `pairPinOk_sound`: the same bound; `pairPinOk_of`: the assembly from the conjuncts.
-/

@[expose] public noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Certificate KAM.Certificate.CertArith KAM.CertificateSharp.Packed

/-- The data of the pinned cell check: `PairData` and the candidates' pinned norm bounds. -/
structure PairPin (α : Type) extends PairData α where
  nbS : ℕ → α
  nbY : ℕ → α

section Defs

variable {α : Type} [CertArith α] (n : ℕ) (W : CertWeight) (jb : JBook) (d : ℕ) (D : PairPin α)

/-- The pinned candidate nodes. -/
def PairPin.pS (k : ℕ) : JNode α := candNode jb (D.xS k) (D.nbS k)

def PairPin.pY (k : ℕ) : JNode α := candNode jb (D.xY k) (D.nbY k)

/-- `S - c_S` on the pinned nodes. -/
def PairPin.smP (k : ℕ) : JNode α := if k = 0 then D.sm0 else D.pS jb k

def PairPin.ra (k : ℕ) : JNode α := if k = 0 then D.ra0 else D.r2 k

def PairPin.rr2 : α := upAdd D.rdx2 D.rdy2

def PairPin.rkin : α := upAdd D.rpx2 D.rpy2

def PairPin.re2 : α := upAdd D.rss D.rr2

/-- **The cell check of the pair function, pinned candidates** (PREVIEW-PACKEDTF-1 K1): as
`pairCellOk`, with the candidates' norm bounds pinned once (`candPinOk`). -/
def pairPinOk : Bool :=
  jBookOk n W jb && decide (0 < D.M) && decide (monoDeg d (D.mons 0) = 0) &&
    tfMulOk n W jb d D.M D.mons (D.pg 0) (D.tl 0) D.dx D.dx D.dx2 D.rdx D.rdx D.rdx2 &&
    tfMulOk n W jb d D.M D.mons (D.pg 1) (D.tl 1) D.dy D.dy D.dy2 D.rdy D.rdy D.rdy2 &&
    tfMulOk n W jb d D.M D.mons (D.pg 2) (D.tl 2) D.px D.px D.px2 D.rpx D.rpx D.rpx2 &&
    tfMulOk n W jb d D.M D.mons (D.pg 3) (D.tl 3) D.py D.py D.py2 D.rpy D.rpy D.rpy2 &&
    (List.range D.M).all (fun k => tfAddOk n W jb (D.dx2 k) (D.dy2 k) (D.r2 k)) &&
    (List.range D.M).all (fun k => tfAddOk n W jb (D.px2 k) (D.py2 k) (D.kin k)) &&
    (List.range D.M).all (fun k =>
      candPinOk W jb (D.xS k) (D.nbS k) && candPinOk W jb (D.xY k) (D.nbY k)) &&
    -- sqrt r₂ on S
    tfAffZOk n W jb (-(D.cA * 2 ^ jb.P).num) false (D.r2 0) D.ra0 &&
    decide (((D.cA * 2 ^ jb.P).den = 1)) &&
    tfAffZOk n W jb (-(D.cS * 2 ^ jb.P).num) false (D.pS jb 0) D.sm0 &&
    decide (((D.cS * 2 ^ jb.P).den = 1)) &&
    tfMulOk n W jb d D.M D.mons (D.pg 4) (D.tl 4) (D.pS jb) (D.pS jb) D.ss (ofInt 0) (ofInt 0)
      D.rss &&
    (List.range D.M).all (fun k => tfAffZOk n W jb 0 true (D.r2 k) (D.mr2 k)) &&
    (List.range D.M).all (fun k => tfAddOk n W jb (D.ss k) (D.mr2 k) (D.e2 k)) &&
    tfSqrtOk D.M ((List.range D.M).map D.ra) D.rr2 ((List.range D.M).map (D.smP jb))
      (ofInt 0) ((List.range D.M).map D.e2) D.re2 D.cA D.c1 D.cS D.s0 D.rs &&
    -- 1/s on Y
    tfMulOk n W jb d D.M D.mons (D.pg 5) (D.tl 5) (D.pS jb) (D.pY jb) D.sy D.rs (ofInt 0)
      D.rsy &&
    (List.range D.M).all (fun k =>
      tfAffZOk n W jb (if k = 0 then 2 ^ jb.P else 0) true (D.sy k) (D.e1 k)) &&
    tfInvOk D.M ((List.range D.M).map D.e1) D.rsy ((List.range D.M).map (D.pY jb)) D.c D.ri &&
    -- f̃ = (z_h/2^P) kin + (z_n/2^P) y
    (List.range D.M).all (fun k => tfScaleZOk n W jb D.zh (D.kin k) (D.kh k)) &&
    ble (upMul (ofRatUp ((D.zh.natAbs : ℚ) / 2 ^ jb.P)) D.rkin) D.rkh &&
    (List.range D.M).all (fun k => tfScaleZOk n W jb D.zn (D.pY jb k) (D.ny k)) &&
    ble (upMul (ofRatUp ((D.zn.natAbs : ℚ) / 2 ^ jb.P)) D.ri) D.rny &&
    (List.range D.M).all (fun k => tfAddOk n W jb (D.kh k) (D.ny k) (D.f k)) &&
    tfBoundOk d D.M D.mons ((List.range D.M).map D.f) (upAdd D.rkh D.rny) D.s D.eta

end Defs

section Sound

variable {α : Type} [CertArith α] [LawfulCertArith α] {n : ℕ} {W : CertWeight} {jb : JBook}
  {d : ℕ}

/-- **Soundness of the pinned cell check**: models of the four leaves give the per-cell bound of
`f̃ = (z_h/2^P)(Px² + Py²) + (z_n/2^P) / sqrt(dx² + dy²)` on `T_ρ × D(s)`. -/
theorem pairPinOk_sound {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) {D : PairPin α}
    {Dx Dy Px Py : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hdx : TFModel n W jb d D.M D.mons D.dx D.rdx Dx)
    (hdy : TFModel n W jb d D.M D.mons D.dy D.rdy Dy)
    (hpx : TFModel n W jb d D.M D.mons D.px D.rpx Px)
    (hpy : TFModel n W jb d D.M D.mons D.py D.rpy Py)
    (h : pairPinOk n W jb d D = true) :
    ∀ θ ∈ complexStrip n W.rho, ∀ u ∈ polyDisc d D.s,
      ‖(D.zh : ℂ) / 2 ^ jb.P * (Px θ u * Px θ u + Py θ u * Py θ u) +
        (D.zn : ℂ) / 2 ^ jb.P * (sqrtE (Dx θ u * Dx θ u + Dy θ u * Dy θ u))⁻¹‖ ≤ D.eta := by
  simp only [pairPinOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbook, hM⟩, h0⟩, hm0⟩, hm1⟩, hm2⟩, hm3⟩, ha0⟩, ha1⟩,
    hcand⟩, hsA⟩, hdA⟩, hsS⟩, hdS⟩, hm4⟩, hneg⟩, he2⟩, hsq⟩, hm5⟩, he1⟩, hinv⟩, hk1⟩, hk2⟩, hn1⟩,
    hn2⟩, hf⟩, hbd⟩ := h
  have B := jBookOk_spec hbook
  -- the products and sums of the leaves
  have mdx2 := tfMulOk_model hW B hdx hdx hm0
  have mdy2 := tfMulOk_model hW B hdy hdy hm1
  have mpx2 := tfMulOk_model hW B hpx hpx hm2
  have mpy2 := tfMulOk_model hW B hpy hpy hm3
  have mr2 := TFModel.add hW B mdx2 mdy2 (all_range ha0)
  have mkin := TFModel.add hW B mpx2 mpy2 (all_range ha1)
  -- the candidates
  have hc := all_range hcand
  simp only [Bool.and_eq_true] at hc
  obtain ⟨φS, hNS, hTS⟩ := TFModel.candPin (α := α) (d := d) (mons := D.mons) hW B
    (x := D.xS) (nb := D.nbS) (fun k hk => (hc k hk).1)
  obtain ⟨φY, hNY, hTY⟩ := TFModel.candPin (α := α) (d := d) (mons := D.mons) hW B
    (x := D.xY) (nb := D.nbY) (fun k hk => (hc k hk).2)
  have mS : TFModel n W jb d D.M D.mons (D.pS jb) (ofInt 0) (tfPoly D.M D.mons φS) :=
    ⟨φS, hNS, hTS⟩
  have mY : TFModel n W jb d D.M D.mons (D.pY jb) (ofInt 0) (tfPoly D.M D.mons φY) :=
    ⟨φY, hNY, hTY⟩
  -- the dyadic constants
  have hcA : ((-(D.cA * 2 ^ jb.P).num : ℤ) : ℂ) / 2 ^ jb.P = -(D.cA : ℂ) := by
    have h1 : ((D.cA * 2 ^ jb.P).num : ℚ) = D.cA * 2 ^ jb.P := by
      have := Rat.num_div_den (D.cA * 2 ^ jb.P)
      rw [hdA, Nat.cast_one, div_one] at this
      exact this
    have h2 : (((D.cA * 2 ^ jb.P).num : ℤ) : ℂ) = ((D.cA * 2 ^ jb.P : ℚ) : ℂ) := by
      rw [← h1]
      push_cast
      rfl
    push_cast
    rw [h2]
    push_cast
    field_simp
  have hcS : ((-(D.cS * 2 ^ jb.P).num : ℤ) : ℂ) / 2 ^ jb.P = -(D.cS : ℂ) := by
    have h1 : ((D.cS * 2 ^ jb.P).num : ℚ) = D.cS * 2 ^ jb.P := by
      have := Rat.num_div_den (D.cS * 2 ^ jb.P)
      rw [hdS, Nat.cast_one, div_one] at this
      exact this
    have h2 : (((D.cS * 2 ^ jb.P).num : ℤ) : ℂ) = ((D.cS * 2 ^ jb.P : ℚ) : ℂ) := by
      rw [← h1]
      push_cast
      rfl
    push_cast
    rw [h2]
    push_cast
    field_simp
  -- sqrt r₂ on S
  have mA := (TFModel.shift0 hW B hM h0 mr2 hsA).congr (g := fun θ u =>
    (Dx θ u * Dx θ u + Dy θ u * Dy θ u) - (D.cA : ℂ)) fun θ _ u _ => by rw [hcA]; ring
  have mSm := (TFModel.shift0 hW B hM h0 mS hsS).congr (g := fun θ u =>
    tfPoly D.M D.mons φS θ u - (D.cS : ℂ)) fun θ _ u _ => by rw [hcS]; ring
  have mSS := tfMulOk_model hW B mS mS hm4
  have mmr2 := TFModel.affz hW B hM h0 mr2 (z := 0) (neg := true)
    (fun k hk => by simpa using all_range hneg k hk)
  have mE2 := (TFModel.add hW B mSS mmr2 (all_range he2)).congr (g := fun θ u =>
    tfPoly D.M D.mons φS θ u ^ 2 - (Dx θ u * Dx θ u + Dy θ u * Dy θ u)) fun θ _ u _ => by
      simp only [Int.cast_zero, zero_div, ↓reduceIte, zero_add]
      ring
  have ms := TFModel.sqrt hW mA mSm mE2 hNS hsq
  -- 1/s on Y
  have mSY := tfMulOk_model hW B ms mY hm5
  have mE1 := (TFModel.affz hW B hM h0 mSY (z := 2 ^ jb.P) (neg := true) (all_range he1)).congr
    (g := fun θ u => 1 - sqrtE (Dx θ u * Dx θ u + Dy θ u * Dy θ u) * tfPoly D.M D.mons φY θ u)
    fun θ _ u _ => by
      simp only [↓reduceIte]
      push_cast
      rw [div_self (pow_ne_zero _ two_ne_zero)]
      ring
  have my := TFModel.inv hW mE1 hNY hinv
  -- f̃
  have mkh := TFModel.scalez hW B mkin (all_range hk1) hk2
  have mny := TFModel.scalez hW B my (all_range hn1) hn2
  have mf := TFModel.add hW B mkh mny (all_range hf)
  exact fun θ hθ u hu => TFModel.bound hW mf hbd hθ hu

end Sound

section Assemble

variable {α : Type} [CertArith α] {n : ℕ} {W : CertWeight} {jb : JBook} {d : ℕ}

/-- **The pinned cell from its conjuncts.** -/
theorem pairPinOk_of {D : PairPin α} (hbook : jBookOk n W jb = true) (hM : 0 < D.M)
    (h0 : monoDeg d (D.mons 0) = 0)
    (hm0 : tfMulOk n W jb d D.M D.mons (D.pg 0) (D.tl 0) D.dx D.dx D.dx2 D.rdx D.rdx D.rdx2 = true)
    (hm1 : tfMulOk n W jb d D.M D.mons (D.pg 1) (D.tl 1) D.dy D.dy D.dy2 D.rdy D.rdy D.rdy2 = true)
    (hm2 : tfMulOk n W jb d D.M D.mons (D.pg 2) (D.tl 2) D.px D.px D.px2 D.rpx D.rpx D.rpx2 = true)
    (hm3 : tfMulOk n W jb d D.M D.mons (D.pg 3) (D.tl 3) D.py D.py D.py2 D.rpy D.rpy D.rpy2 = true)
    (ha0 : ∀ k < D.M, tfAddOk n W jb (D.dx2 k) (D.dy2 k) (D.r2 k) = true)
    (ha1 : ∀ k < D.M, tfAddOk n W jb (D.px2 k) (D.py2 k) (D.kin k) = true)
    (hcand : ∀ k < D.M,
      (candPinOk W jb (D.xS k) (D.nbS k) && candPinOk W jb (D.xY k) (D.nbY k)) = true)
    (hsA : tfAffZOk n W jb (-(D.cA * 2 ^ jb.P).num) false (D.r2 0) D.ra0 = true)
    (hdA : (D.cA * 2 ^ jb.P).den = 1)
    (hsS : tfAffZOk n W jb (-(D.cS * 2 ^ jb.P).num) false (D.pS jb 0) D.sm0 = true)
    (hdS : (D.cS * 2 ^ jb.P).den = 1)
    (hm4 : tfMulOk n W jb d D.M D.mons (D.pg 4) (D.tl 4) (D.pS jb) (D.pS jb) D.ss (ofInt 0)
      (ofInt 0) D.rss = true)
    (hneg : ∀ k < D.M, tfAffZOk n W jb 0 true (D.r2 k) (D.mr2 k) = true)
    (he2 : ∀ k < D.M, tfAddOk n W jb (D.ss k) (D.mr2 k) (D.e2 k) = true)
    (hsq : tfSqrtOk D.M ((List.range D.M).map D.ra) D.rr2 ((List.range D.M).map (D.smP jb))
      (ofInt 0) ((List.range D.M).map D.e2) D.re2 D.cA D.c1 D.cS D.s0 D.rs = true)
    (hm5 : tfMulOk n W jb d D.M D.mons (D.pg 5) (D.tl 5) (D.pS jb) (D.pY jb) D.sy D.rs (ofInt 0)
      D.rsy = true)
    (he1 : ∀ k < D.M,
      tfAffZOk n W jb (if k = 0 then 2 ^ jb.P else 0) true (D.sy k) (D.e1 k) = true)
    (hinv : tfInvOk D.M ((List.range D.M).map D.e1) D.rsy ((List.range D.M).map (D.pY jb)) D.c
      D.ri = true)
    (hk1 : ∀ k < D.M, tfScaleZOk n W jb D.zh (D.kin k) (D.kh k) = true)
    (hk2 : ble (upMul (ofRatUp ((D.zh.natAbs : ℚ) / 2 ^ jb.P)) D.rkin) D.rkh = true)
    (hn1 : ∀ k < D.M, tfScaleZOk n W jb D.zn (D.pY jb k) (D.ny k) = true)
    (hn2 : ble (upMul (ofRatUp ((D.zn.natAbs : ℚ) / 2 ^ jb.P)) D.ri) D.rny = true)
    (hf : ∀ k < D.M, tfAddOk n W jb (D.kh k) (D.ny k) (D.f k) = true)
    (hbd : tfBoundOk d D.M D.mons ((List.range D.M).map D.f) (upAdd D.rkh D.rny) D.s D.eta = true) :
    pairPinOk n W jb d D = true := by
  simp only [pairPinOk, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbook, hM⟩, h0⟩, hm0⟩, hm1⟩, hm2⟩, hm3⟩, all_range_of ha0⟩,
    all_range_of ha1⟩, all_range_of hcand⟩, hsA⟩, hdA⟩, hsS⟩, hdS⟩, hm4⟩, all_range_of hneg⟩,
    all_range_of he2⟩, hsq⟩, hm5⟩, all_range_of he1⟩, hinv⟩, all_range_of hk1⟩, hk2⟩,
    all_range_of hn1⟩, hn2⟩, all_range_of hf⟩, hbd⟩

end Assemble

end KAM.CertificateSharp.PackedTF
