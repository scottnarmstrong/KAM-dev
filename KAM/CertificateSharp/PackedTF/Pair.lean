/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.Model

/-!
# The cell check of the pair function (`HD11964-PILOT.md` §6.3, the two-angle part of a cell)

The program of one cell that the HD-LAYER measurement runs (`applications/hd11964/scripts/tf_slice.py`):
from Taylor × Fourier models of `dx = q_cx - q_bx`, `dy`, `Px = p_cx + p_bx`, `Py` (the leaves),

* the truncated products `dx²`, `dy²`, `Px²`, `Py²`; the sums `r₂ = dx² + dy²`, `kin = Px² + Py²`;
* `s = sqrt r₂` on the candidate `S`, with the models of `r₂ - c_A` and `S - c_S` (one shifted
  constant coefficient each) and of the residual `S² - r₂`;
* `y = 1/s` on the candidate `Y`, with the residual model `1 - s Y`;
* `f̃ = (z_h/2^P) kin + (z_n/2^P) y`, i.e. `|P|²/2 - ν̃/|q_c - q_b|` for `z_h = 2^(P-1)`,
  `z_n = -ν̃ 2^P`;
* the per-cell bound `sup |f̃| ≤ η` on `T_ρ × D(s)`.

`pairCellOk` is the conjunction of every block of that program over node families (untrusted data),
and `pairCellOk_sound` its soundness: given models of the four leaves, the bound holds. In the
measurement each conjunct is decided by `decide +kernel` in its own process (the probes); the single
theorem over all of them (the production assembly, with the probes' nodes in a shared data module)
is not built here.
-/

@[expose] public noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Certificate KAM.Certificate.CertArith KAM.CertificateSharp.Packed

/-- The data of the pair-function program of one cell (untrusted; `pairCellOk` checks it). -/
structure PairData (α : Type) where
  M : ℕ
  mons : ℕ → List ℕ
  /-- the leaves -/
  dx : ℕ → JNode α
  dy : ℕ → JNode α
  px : ℕ → JNode α
  py : ℕ → JNode α
  rdx : α
  rdy : α
  rpx : α
  rpy : α
  /-- the pair tables `pg i`, `tl i` of the products `i = 0..5` (`dx²`, `dy²`, `Px²`, `Py²`, `S S`,
  `s Y`) -/
  pg : ℕ → ℕ → List (ℕ × ℕ)
  tl : ℕ → List (ℕ × ℕ)
  /-- the products and their remainders -/
  dx2 : ℕ → JNode α
  dy2 : ℕ → JNode α
  px2 : ℕ → JNode α
  py2 : ℕ → JNode α
  ss : ℕ → JNode α
  sy : ℕ → JNode α
  rdx2 : α
  rdy2 : α
  rpx2 : α
  rpy2 : α
  rss : α
  rsy : α
  /-- the sums -/
  r2 : ℕ → JNode α
  kin : ℕ → JNode α
  /-- the candidates `S`, `Y` -/
  xS : ℕ → PC
  xY : ℕ → PC
  /-- the witnesses: shifted constants, residuals, constants, remainders -/
  ra0 : JNode α
  sm0 : JNode α
  mr2 : ℕ → JNode α
  e2 : ℕ → JNode α
  e1 : ℕ → JNode α
  cA : ℚ
  c1 : ℚ
  cS : ℚ
  s0 : ℚ
  c : ℚ
  rs : α
  ri : α
  /-- the final combination -/
  zh : ℤ
  zn : ℤ
  kh : ℕ → JNode α
  ny : ℕ → JNode α
  rkh : α
  rny : α
  f : ℕ → JNode α
  /-- the bound -/
  s : ℚ
  eta : ℚ

section Defs

variable {α : Type} [CertArith α] (n : ℕ) (W : CertWeight) (jb : JBook) (d : ℕ) (D : PairData α)

/-- The candidate nodes. -/
def PairData.nS (k : ℕ) : JNode α := jCand W jb (D.xS k)

def PairData.nY (k : ℕ) : JNode α := jCand W jb (D.xY k)

/-- `r₂ - c_A` and `S - c_S`: the constant coefficient shifted, the others shared. -/
def PairData.ra (k : ℕ) : JNode α := if k = 0 then D.ra0 else D.r2 k

def PairData.sm (k : ℕ) : JNode α := if k = 0 then D.sm0 else D.nS W jb k

/-- The remainders of the sums. -/
def PairData.rr2 : α := upAdd D.rdx2 D.rdy2

def PairData.rkin : α := upAdd D.rpx2 D.rpy2

def PairData.re2 : α := upAdd D.rss D.rr2

/-- One truncated product: the table checks, every coefficient block, the remainder block. -/
def tfMulOk (M : ℕ) (mons : ℕ → List ℕ) (pg : ℕ → List (ℕ × ℕ)) (tl : List (ℕ × ℕ))
    (nA nB nC : ℕ → JNode α) (rA rB rC : α) : Bool :=
  partOk M ((List.range M).flatMap pg ++ tl) && pgOk d M mons pg &&
    (List.range M).all (fun k => tfCoefOk n W jb ((pg k).map fun p => (nA p.1, nB p.2)) (nC k)) &&
    tfRadOk M tl ((List.range M).map nA) ((List.range M).map nB) rA rB rC

/-- **The cell check of the pair function.** -/
def pairCellOk : Bool :=
  jBookOk n W jb && decide (0 < D.M) && decide (monoDeg d (D.mons 0) = 0) &&
    tfMulOk n W jb d D.M D.mons (D.pg 0) (D.tl 0) D.dx D.dx D.dx2 D.rdx D.rdx D.rdx2 &&
    tfMulOk n W jb d D.M D.mons (D.pg 1) (D.tl 1) D.dy D.dy D.dy2 D.rdy D.rdy D.rdy2 &&
    tfMulOk n W jb d D.M D.mons (D.pg 2) (D.tl 2) D.px D.px D.px2 D.rpx D.rpx D.rpx2 &&
    tfMulOk n W jb d D.M D.mons (D.pg 3) (D.tl 3) D.py D.py D.py2 D.rpy D.rpy D.rpy2 &&
    (List.range D.M).all (fun k => tfAddOk n W jb (D.dx2 k) (D.dy2 k) (D.r2 k)) &&
    (List.range D.M).all (fun k => tfAddOk n W jb (D.px2 k) (D.py2 k) (D.kin k)) &&
    (List.range D.M).all (fun k =>
      boxOk jb.Lb jb.lb (D.xS k).re && boxOk jb.Lb jb.lb (D.xS k).im &&
      boxOk jb.Lb jb.lb (D.xY k).re && boxOk jb.Lb jb.lb (D.xY k).im) &&
    -- sqrt r₂ on S
    tfAffZOk n W jb (-(D.cA * 2 ^ jb.P).num) false (D.r2 0) D.ra0 &&
    decide (((D.cA * 2 ^ jb.P).den = 1)) &&
    tfAffZOk n W jb (-(D.cS * 2 ^ jb.P).num) false (D.nS W jb 0) D.sm0 &&
    decide (((D.cS * 2 ^ jb.P).den = 1)) &&
    tfMulOk n W jb d D.M D.mons (D.pg 4) (D.tl 4) (D.nS W jb) (D.nS W jb) D.ss (ofInt 0) (ofInt 0)
      D.rss &&
    (List.range D.M).all (fun k => tfAffZOk n W jb 0 true (D.r2 k) (D.mr2 k)) &&
    (List.range D.M).all (fun k => tfAddOk n W jb (D.ss k) (D.mr2 k) (D.e2 k)) &&
    tfSqrtOk D.M ((List.range D.M).map D.ra) D.rr2 ((List.range D.M).map (D.sm W jb))
      (ofInt 0) ((List.range D.M).map D.e2) D.re2 D.cA D.c1 D.cS D.s0 D.rs &&
    -- 1/s on Y
    tfMulOk n W jb d D.M D.mons (D.pg 5) (D.tl 5) (D.nS W jb) (D.nY W jb) D.sy D.rs (ofInt 0)
      D.rsy &&
    (List.range D.M).all (fun k =>
      tfAffZOk n W jb (if k = 0 then 2 ^ jb.P else 0) true (D.sy k) (D.e1 k)) &&
    tfInvOk D.M ((List.range D.M).map D.e1) D.rsy ((List.range D.M).map (D.nY W jb)) D.c D.ri &&
    -- f̃ = (z_h/2^P) kin + (z_n/2^P) y
    (List.range D.M).all (fun k => tfScaleZOk n W jb D.zh (D.kin k) (D.kh k)) &&
    ble (upMul (ofRatUp ((D.zh.natAbs : ℚ) / 2 ^ jb.P)) D.rkin) D.rkh &&
    (List.range D.M).all (fun k => tfScaleZOk n W jb D.zn (D.nY W jb k) (D.ny k)) &&
    ble (upMul (ofRatUp ((D.zn.natAbs : ℚ) / 2 ^ jb.P)) D.ri) D.rny &&
    (List.range D.M).all (fun k => tfAddOk n W jb (D.kh k) (D.ny k) (D.f k)) &&
    tfBoundOk d D.M D.mons ((List.range D.M).map D.f) (upAdd D.rkh D.rny) D.s D.eta

end Defs

section Sound

variable {α : Type} [CertArith α] [LawfulCertArith α] {n : ℕ} {W : CertWeight} {jb : JBook}
  {d : ℕ}

theorem tfMulOk_model {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) (B : JBookFacts n W jb)
    {M : ℕ} {mons : ℕ → List ℕ} {pg : ℕ → List (ℕ × ℕ)} {tl : List (ℕ × ℕ)}
    {nA nB nC : ℕ → JNode α} {rA rB rC : α} {f g : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hf : TFModel n W jb d M mons nA rA f) (hg : TFModel n W jb d M mons nB rB g)
    (h : tfMulOk n W jb d M mons pg tl nA nB nC rA rB rC = true) :
    TFModel n W jb d M mons nC rC (fun θ u => f θ u * g θ u) := by
  simp only [tfMulOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hpart, hpg⟩, hC⟩, hR⟩ := h
  exact TFModel.mul hW B hpart hpg hf hg hC hR

theorem all_range {p : ℕ → Bool} {M : ℕ} (h : ((List.range M).all p) = true) :
    ∀ k < M, p k = true := by
  simp only [List.all_eq_true, List.mem_range] at h
  exact h

/-- **Soundness of the cell check**: models of the four leaves give the per-cell bound of
`f̃ = (z_h/2^P)(Px² + Py²) + (z_n/2^P) / sqrt(dx² + dy²)` on `T_ρ × D(s)`. -/
theorem pairCellOk_sound {sw Nw : ℕ} (hW : checkWeight W sw Nw = true) {D : PairData α}
    {Dx Dy Px Py : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hdx : TFModel n W jb d D.M D.mons D.dx D.rdx Dx)
    (hdy : TFModel n W jb d D.M D.mons D.dy D.rdy Dy)
    (hpx : TFModel n W jb d D.M D.mons D.px D.rpx Px)
    (hpy : TFModel n W jb d D.M D.mons D.py D.rpy Py)
    (h : pairCellOk n W jb d D = true) :
    ∀ θ ∈ complexStrip n W.rho, ∀ u ∈ polyDisc d D.s,
      ‖(D.zh : ℂ) / 2 ^ jb.P * (Px θ u * Px θ u + Py θ u * Py θ u) +
        (D.zn : ℂ) / 2 ^ jb.P * (sqrtE (Dx θ u * Dx θ u + Dy θ u * Dy θ u))⁻¹‖ ≤ D.eta := by
  simp only [pairCellOk, Bool.and_eq_true, decide_eq_true_eq] at h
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
  obtain ⟨φS, hNS, hTS⟩ := TFModel.cand (α := α) (d := d) (mons := D.mons) hW B
    (x := D.xS) (fun k hk => ⟨(hc k hk).1.1.1, (hc k hk).1.1.2⟩)
  obtain ⟨φY, hNY, hTY⟩ := TFModel.cand (α := α) (d := d) (mons := D.mons) hW B
    (x := D.xY) (fun k hk => ⟨(hc k hk).1.2, (hc k hk).2⟩)
  have mS : TFModel n W jb d D.M D.mons (D.nS W jb) (ofInt 0) (tfPoly D.M D.mons φS) :=
    ⟨φS, hNS, hTS⟩
  have mY : TFModel n W jb d D.M D.mons (D.nY W jb) (ofInt 0) (tfPoly D.M D.mons φY) :=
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

end KAM.CertificateSharp.PackedTF
