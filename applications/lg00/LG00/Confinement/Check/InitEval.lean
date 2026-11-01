/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Confinement.Check.Embedding
public import KAM.Certificate.Torsion.Average

/-!
# LG00-CONF: the emitted torus at the initial angle (TF7)

An exact evaluation, in the certificate's backend ball arithmetic (`KAM.Certificate.CertBall`), of
the emitted action `a₁` at an initial angle `θ₀` of the Table 3 point (`lg00IsInitAngle`):

* at `θ₀`, `e^{2πiθ₀ⱼ} = (X₀ⱼ + iY₀ⱼ)/ρⱼ` with `ρⱼ = √(X₀ⱼ² + Y₀ⱼ²)`; from rational bounds
  `ρ_lo ≤ ρⱼ ≤ ρ_hi` (`InitAngleData`, checked by `checkRhoEncl`), `e^{2πiθ₀ⱼ}` lies in the rational
  ball of centre `(X₀ⱼ + iY₀ⱼ) t` (`t` the midpoint of `[1/ρ_hi, 1/ρ_lo]`) and radius
  `ρ_hi (1/ρ_lo − 1/ρ_hi)/2` (`eBall`);
* the characters `χ_k(θ₀) = Π_j e^{2πik_jθ₀ⱼ}` from power tables of `e^{±2πiθ₀ⱼ}` (`powList`);
* each pair `c χ_k + c̄ χ_{−k}` and their sum (`polyBallAt`), times a ball of `(2π)^d`
  (`compBallAt`): `actBallAt c ρd ∋ a₁(θ₀) = (c.K (ι θ₀)).2 0` (`mem_actBallAt`).

`checkSepLower c ρd Â` / `checkSepUpper c ρd Ǎ` give `Re a₁(θ₀) ≤ Â` / `Ǎ ≤ Re a₁(θ₀)` (TF7).
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM.Application.Confinement

open KAM KAM.Certificate KAM.Application CertArith CertBall

variable {α : Type} [CertArith α]

/-- Rational bounds of `ρⱼ = √(X₀ⱼ² + Y₀ⱼ²)` (emitted data). -/
structure InitAngleData where
  rhoLo : Fin 2 → ℚ
  rhoHi : Fin 2 → ℚ

/-- `0 < ρ_lo`, `0 < ρ_hi`, `ρ_lo² ≤ X₀ⱼ² + Y₀ⱼ² ≤ ρ_hi²` for both `j`. -/
def checkRhoEncl (ρd : InitAngleData) : Bool :=
  decide (∀ j : Fin 2, 0 < ρd.rhoLo j ∧ 0 < ρd.rhoHi j ∧
    ρd.rhoLo j ^ 2 ≤ lg00X0Q j ^ 2 + lg00Y0Q j ^ 2 ∧ lg00X0Q j ^ 2 + lg00Y0Q j ^ 2 ≤ ρd.rhoHi j ^ 2)

/-- A ball containing every `w` with `‖w − (a + b i)‖ ≤ r` (rational data). -/
def ratBall (a b r : ℚ) : CertBall α :=
  ⟨⟨ofRatUp a, ofRatUp b⟩, upAdd (ofRatUp r)
    (upAdd (upAdd (ofRatUp a) (neg (ofRatDown a))) (upAdd (ofRatUp b) (neg (ofRatDown b))))⟩

/-- The ball of `e^{2πiθ₀ⱼ}`. -/
def eBall (ρd : InitAngleData) (j : Fin 2) : CertBall α :=
  let t := (1 / ρd.rhoLo j + 1 / ρd.rhoHi j) / 2
  ratBall (lg00X0Q j * t) (lg00Y0Q j * t) (ρd.rhoHi j * ((1 / ρd.rhoLo j - 1 / ρd.rhoHi j) / 2))

/-- The conjugate ball. -/
def conjBall (b : CertBall α) : CertBall α := ⟨b.c.conj, b.r⟩

/-- `[cur, cur b, …, cur bᵐ]`. -/
def powList (b : CertBall α) : ℕ → CertBall α → List (CertBall α)
  | 0, cur => [cur]
  | m + 1, cur => cur :: powList b m (times cur b)

/-- The largest `|kⱼ|` of the keys of real Fourier data. -/
def maxKeyAbs (P : CertRealPoly α) : ℕ :=
  (P.half.map fun t => max (t.1.getD 0 0).natAbs (t.1.getD 1 0).natAbs).foldr max 0

/-- The ball of `e^{2πimθ₀ⱼ}` for `m ∈ ℤ`, from the tables of `e^{±2πiθ₀ⱼ}`. -/
def zpowBall (pos neg : List (CertBall α)) (m : ℤ) : CertBall α :=
  if 0 ≤ m then pos.getD m.toNat oneBall else neg.getD (-m).toNat oneBall

/-- The ball of `χ_k(θ₀)`. -/
def charBall (T : Fin 2 → List (CertBall α) × List (CertBall α)) (k : CertKey) : CertBall α :=
  times (zpowBall (T 0).1 (T 0).2 (k.getD 0 0)) (zpowBall (T 1).1 (T 1).2 (k.getD 1 0))

/-- The power tables of `e^{±2πiθ₀ⱼ}` up to `M`. -/
def powTables (ρd : InitAngleData) (M : ℕ) (j : Fin 2) :
    List (CertBall α) × List (CertBall α) :=
  (powList (eBall ρd j) M oneBall, powList (conjBall (eBall ρd j)) M oneBall)

/-- The ball of `P(θ₀)` for real Fourier data `P`. -/
def polyBallAt (ρd : InitAngleData) (P : CertRealPoly α) : CertBall α :=
  let T := powTables ρd (maxKeyAbs P)
  plus ⟨⟨P.zero, ofInt 0⟩, ofInt 0⟩ (CertBall.listSum (P.half.map fun t =>
    plus (times ⟨t.2, ofInt 0⟩ (charBall T t.1))
      (times ⟨t.2.conj, ofInt 0⟩ (conjBall (charBall T t.1)))))

/-- The ball of `(2π)^d`. -/
def piPowBall (d : ℤ) : CertBall α :=
  ratBall ((ballPiLo d + ballPiHi d) / 2) 0 ((ballPiHi d - ballPiLo d) / 2)

/-- The ball of the component `(2π)^d P(θ₀)` (`0` if missing). -/
def compBallAt (ρd : InitAngleData) (d : ℤ) : Option (CertRealPoly α) → CertBall α
  | none => ⟨⟨ofInt 0, ofInt 0⟩, ofInt 0⟩
  | some P => times (piPowBall d) (polyBallAt ρd P)

/-- The ball of the emitted `a₁` at the initial angle. -/
def actBallAt (c : TorusCertificate 2 α) (ρd : InitAngleData) : CertBall α :=
  compBallAt ρd (c.emb.actionDeg.getD 0 0) c.emb.action[0]?

/-- **TF7, lower torus**: `Re a₁(θ₀) ≤ Â`. -/
def checkSepLower (c : TorusCertificate 2 α) (ρd : InitAngleData) (Ahat : ℚ) : Bool :=
  checkRhoEncl ρd && ble (upAdd (actBallAt c ρd).c.re (actBallAt c ρd).r) (ofRatDown Ahat)

/-- **TF7, upper torus**: `Ǎ ≤ Re a₁(θ₀)`. -/
def checkSepUpper (c : TorusCertificate 2 α) (ρd : InitAngleData) (Acheck : ℚ) : Bool :=
  checkRhoEncl ρd &&
    ble (ofRatUp Acheck) (neg (upAdd (neg (actBallAt c ρd).c.re) (actBallAt c ρd).r))

section Sound

variable [LawfulCertArith α]

theorem mem_ratBall {w : ℂ} {a b r : ℚ} (h : ‖w - ((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤ r) :
    Mem w (ratBall (α := α) a b r) := by
  unfold Mem ratBall
  simp only [CC.toC]
  have ha1 := LawfulCertArith.ofRatUp_ge (α := α) a
  have ha2 := LawfulCertArith.ofRatDown_le (α := α) a
  have hb1 := LawfulCertArith.ofRatUp_ge (α := α) b
  have hb2 := LawfulCertArith.ofRatDown_le (α := α) b
  have hr := LawfulCertArith.ofRatUp_ge (α := α) r
  have u1 := LawfulCertArith.upAdd_ge (ofRatUp (α := α) a) (neg (ofRatDown a))
  have u2 := LawfulCertArith.upAdd_ge (ofRatUp (α := α) b) (neg (ofRatDown b))
  have u3 := LawfulCertArith.upAdd_ge (upAdd (ofRatUp (α := α) a) (neg (ofRatDown a)))
    (upAdd (ofRatUp b) (neg (ofRatDown b)))
  have u4 := LawfulCertArith.upAdd_ge (ofRatUp (α := α) r)
    (upAdd (upAdd (ofRatUp a) (neg (ofRatDown a))) (upAdd (ofRatUp b) (neg (ofRatDown b))))
  rw [LawfulCertArith.val_neg] at u1 u2
  have hd : ‖((a : ℂ) + (b : ℂ) * Complex.I) -
      ⟨val (ofRatUp (α := α) a), val (ofRatUp (α := α) b)⟩‖ ≤
      (val (ofRatUp (α := α) a) - a) + (val (ofRatUp (α := α) b) - b) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  calc ‖w - ⟨val (ofRatUp (α := α) a), val (ofRatUp (α := α) b)⟩‖
      ≤ ‖w - ((a : ℂ) + (b : ℂ) * Complex.I)‖ +
        ‖((a : ℂ) + (b : ℂ) * Complex.I) -
          ⟨val (ofRatUp (α := α) a), val (ofRatUp (α := α) b)⟩‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

theorem mem_conjBall {w : ℂ} {b : CertBall α} (h : Mem w b) :
    Mem ((starRingEnd ℂ) w) (conjBall b) := by
  unfold Mem conjBall at *
  rw [CC.toC_conj, ← map_sub, Complex.norm_conj]
  exact h

theorem mem_powList {w : ℂ} {b : CertBall α} (hb : Mem w b) :
    ∀ (m : ℕ) (cur : CertBall α) (v : ℂ), Mem v cur → ∀ i ≤ m,
      Mem (v * w ^ i) ((powList b m cur).getD i oneBall) := by
  intro m
  induction m with
  | zero =>
    intro cur v hv i hi
    obtain rfl : i = 0 := by omega
    simpa [powList] using hv
  | succ m ih =>
    intro cur v hv i hi
    cases i with
    | zero => simpa [powList] using hv
    | succ i =>
      have := ih (times cur b) (v * w) (mem_times hv hb) i (by omega)
      simpa [powList, pow_succ', mul_assoc] using this

/-- The initial-angle exponential `e^{2πiθⱼ}`. -/
def expAngle (θ : Fin 2 → ℝ) (j : Fin 2) : ℂ := Complex.exp (2 * Real.pi * Complex.I * θ j)

theorem norm_expAngle (θ : Fin 2 → ℝ) (j : Fin 2) : ‖expAngle θ j‖ = 1 := by
  rw [expAngle, show (2 * Real.pi * Complex.I * (θ j : ℂ)) = ((2 * Real.pi * θ j : ℝ) : ℂ) *
    Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem lg00_rho_eq (j : Fin 2) :
    Real.sqrt (2 * lg00Act lg00A0 j) = Real.sqrt ((lg00X0Q j : ℝ) ^ 2 + (lg00Y0Q j : ℝ) ^ 2) := by
  rw [lg00Act_A0, lg00I0Q]
  push_cast
  ring_nf

theorem expAngle_eq {θ : Fin 2 → ℝ} (hθ : lg00IsInitAngle θ) (j : Fin 2) :
    expAngle θ j * (Real.sqrt ((lg00X0Q j : ℝ) ^ 2 + (lg00Y0Q j : ℝ) ^ 2) : ℂ) =
      (lg00X0Q j : ℂ) + (lg00Y0Q j : ℂ) * Complex.I := by
  obtain ⟨hX, hY⟩ := hθ j
  simp only [lg00X, lg00Y, lg00_rho_eq] at hX hY
  set x : ℝ := 2 * Real.pi * θ j with hx
  set ρ : ℝ := Real.sqrt ((lg00X0Q j : ℝ) ^ 2 + (lg00Y0Q j : ℝ) ^ 2)
  have he : expAngle θ j = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    rw [expAngle, show (2 * Real.pi * Complex.I * (θ j : ℂ)) = (x : ℂ) * Complex.I by
      rw [hx]; push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [he]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.ratCast_re,
      Complex.ratCast_im]
    linarith
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.ratCast_re,
      Complex.ratCast_im]
    linarith

theorem mem_eBall {θ : Fin 2 → ℝ} (hθ : lg00IsInitAngle θ) {ρd : InitAngleData}
    (hρ : checkRhoEncl ρd = true) (j : Fin 2) : Mem (expAngle θ j) (eBall (α := α) ρd j) := by
  simp only [checkRhoEncl, decide_eq_true_eq] at hρ
  obtain ⟨hlo, hhi, hlo2, hhi2⟩ := hρ j
  set q : ℝ := (lg00X0Q j : ℝ) ^ 2 + (lg00Y0Q j : ℝ) ^ 2 with hq
  set ρ := Real.sqrt q with hρdef
  set lo : ℝ := (ρd.rhoLo j : ℝ) with hlodef
  set hi : ℝ := (ρd.rhoHi j : ℝ) with hhidef
  have hlo' : 0 < lo := by rw [hlodef]; exact_mod_cast hlo
  have hhi' : 0 < hi := by rw [hhidef]; exact_mod_cast hhi
  have hq0 : 0 ≤ q := by positivity
  have hlo2' : lo ^ 2 ≤ q := by rw [hq, hlodef]; exact_mod_cast hlo2
  have hhi2' : q ≤ hi ^ 2 := by rw [hq, hhidef]; exact_mod_cast hhi2
  have hρlo : lo ≤ ρ := Real.le_sqrt_of_sq_le hlo2'
  have hρpos : 0 < ρ := hlo'.trans_le hρlo
  have hρhi : ρ ≤ hi := by
    rw [hρdef]
    exact (Real.sqrt_le_sqrt hhi2').trans (by rw [Real.sqrt_sq hhi'.le])
  have he := expAngle_eq hθ j
  set t : ℝ := (1 / lo + 1 / hi) / 2 with htdef
  have hinv : |1 / ρ - t| ≤ (1 / lo - 1 / hi) / 2 := by
    have h1 : 1 / hi ≤ 1 / ρ := one_div_le_one_div_of_le hρpos hρhi
    have h2 : 1 / ρ ≤ 1 / lo := one_div_le_one_div_of_le hlo' hρlo
    rw [abs_le, htdef]; constructor <;> linarith
  have hw : expAngle θ j = ((lg00X0Q j : ℂ) + (lg00Y0Q j : ℂ) * Complex.I) * ((1 / ρ : ℝ) : ℂ) := by
    rw [← he, mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel hρpos.ne', Complex.ofReal_one,
      mul_one]
  have hz : ‖(lg00X0Q j : ℂ) + (lg00Y0Q j : ℂ) * Complex.I‖ = ρ := by
    rw [← he, norm_mul, norm_expAngle, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρpos]
  apply mem_ratBall
  have key : (((lg00X0Q j * ((1 / ρd.rhoLo j + 1 / ρd.rhoHi j) / 2) : ℚ) : ℂ) +
      ((lg00Y0Q j * ((1 / ρd.rhoLo j + 1 / ρd.rhoHi j) / 2) : ℚ) : ℂ) * Complex.I) =
        ((lg00X0Q j : ℂ) + (lg00Y0Q j : ℂ) * Complex.I) * ((t : ℝ) : ℂ) := by
    rw [htdef, hlodef, hhidef]; push_cast; ring
  have hr : (((ρd.rhoHi j * ((1 / ρd.rhoLo j - 1 / ρd.rhoHi j) / 2) : ℚ) : ℝ)) =
      hi * ((1 / lo - 1 / hi) / 2) := by
    rw [hlodef, hhidef]; push_cast; ring
  rw [key, hr, hw, ← mul_sub, ← Complex.ofReal_sub, norm_mul, hz, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul hρhi hinv (abs_nonneg _) hhi'.le

theorem character_eq_expAngle (k : Fin 2 → ℤ) (θ : Fin 2 → ℝ) :
    character k (realInclusion 2 θ) = expAngle θ 0 ^ k 0 * expAngle θ 1 ^ k 1 := by
  simp only [character, expAngle, Fin.sum_univ_two, realInclusion_apply, ← Complex.exp_int_mul,
    ← Complex.exp_add]
  congr 1
  ring

theorem zpow_neg_eq_conj_pow {w : ℂ} (hw : ‖w‖ = 1) (m : ℕ) :
    w ^ (-(m : ℤ)) = (starRingEnd ℂ) w ^ m := by
  have hinv : w⁻¹ = (starRingEnd ℂ) w := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hw]; simp
  rw [zpow_neg, zpow_natCast, ← inv_pow, hinv]

theorem mem_zpowBall {w : ℂ} (hw : ‖w‖ = 1) {b : CertBall α} (hb : Mem w b) {M : ℕ} {m : ℤ}
    (hm : m.natAbs ≤ M) :
    Mem (w ^ m) (zpowBall (powList b M oneBall) (powList (conjBall b) M oneBall) m) := by
  unfold zpowBall
  split_ifs with h
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, m = p := ⟨m.toNat, by omega⟩
    have := mem_powList hb M oneBall 1 (mem_one (α := α)) p (by omega)
    simpa using this
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, m = -(p : ℤ) := ⟨(-m).toNat, by omega⟩
    have := mem_powList (mem_conjBall hb) M oneBall 1 (mem_one (α := α)) p (by omega)
    rw [zpow_neg_eq_conj_pow hw]
    simpa using this

theorem le_foldr_max {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

omit [CertArith α] [LawfulCertArith α] in
theorem le_maxKeyAbs {P : CertRealPoly α} {t : CertKey × CC α} (ht : t ∈ P.half) :
    (t.1.getD 0 0).natAbs ≤ maxKeyAbs P ∧ (t.1.getD 1 0).natAbs ≤ maxKeyAbs P := by
  have h : max (t.1.getD 0 0).natAbs (t.1.getD 1 0).natAbs ≤ maxKeyAbs P :=
    le_foldr_max (List.mem_map.2 ⟨t, ht, rfl⟩)
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

theorem mem_polyBallAt {θ : Fin 2 → ℝ} (hθ : lg00IsInitAngle θ) {ρd : InitAngleData}
    (hρ : checkRhoEncl ρd = true) (P : CertRealPoly α) :
    Mem (P.eval 2 (realInclusion 2 θ)) (polyBallAt ρd P) := by
  have he : ∀ j, Mem (expAngle θ j) (eBall (α := α) ρd j) := mem_eBall hθ hρ
  have hchar : ∀ t ∈ P.half, Mem (character (certKeyFun 2 t.1) (realInclusion 2 θ))
      (charBall (α := α) (powTables ρd (maxKeyAbs P)) t.1) := by
    intro t ht
    rw [character_eq_expAngle]
    obtain ⟨h0, h1⟩ := le_maxKeyAbs ht
    exact mem_times (mem_zpowBall (norm_expAngle θ 0) (he 0) h0)
      (mem_zpowBall (norm_expAngle θ 1) (he 1) h1)
  unfold polyBallAt CertRealPoly.eval
  refine mem_plus ?_ ?_
  · have := CertBall.mem_exact (α := α) ⟨P.zero, ofInt 0⟩
    have e : CC.toC (⟨P.zero, ofInt 0⟩ : CC α) = ((val P.zero : ℝ) : ℂ) :=
      Complex.ext (by simp [CC.toC]) (by simp [CC.toC, LawfulCertArith.val_ofInt])
    rwa [e] at this
  · have hL := CertBall.mem_listSum_of (P.half.map fun t =>
      ((t.2.toC * character (certKeyFun 2 t.1) (realInclusion 2 θ) +
        (starRingEnd ℂ) t.2.toC * character (-certKeyFun 2 t.1) (realInclusion 2 θ)),
       plus (times ⟨t.2, ofInt 0⟩ (charBall (powTables ρd (maxKeyAbs P)) t.1))
        (times ⟨t.2.conj, ofInt 0⟩ (conjBall (charBall (powTables ρd (maxKeyAbs P)) t.1)))))
      (by
        intro p hp
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
        refine mem_plus (mem_times (CertBall.mem_exact _) (hchar t ht)) ?_
        have hc := mem_times (CertBall.mem_exact (α := α) t.2.conj) (mem_conjBall (hchar t ht))
        rw [CC.toC_conj] at hc
        have hneg : character (-certKeyFun 2 t.1) (realInclusion 2 θ) =
            (starRingEnd ℂ) (character (certKeyFun 2 t.1) (realInclusion 2 θ)) :=
          character_neg_ofReal _ θ
        rw [hneg]
        exact hc)
    simpa [List.map_map, Function.comp_def] using hL

theorem mem_piPowBall (d : ℤ) : Mem (((2 * Real.pi) ^ d : ℝ) : ℂ) (piPowBall (α := α) d) := by
  apply mem_ratBall
  obtain ⟨h1, h2⟩ := ball_two_pi_zpow_mem d
  have e : (((2 * Real.pi) ^ d : ℝ) : ℂ) - ((((ballPiLo d + ballPiHi d) / 2 : ℚ) : ℂ) +
      ((0 : ℚ) : ℂ) * Complex.I) =
        (((2 * Real.pi) ^ d - ((ballPiLo d : ℝ) + ballPiHi d) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
  push_cast
  constructor <;> linarith

/-- **The emitted `a₁` at an initial angle lies in `actBallAt`.** -/
theorem mem_actBallAt {θ : Fin 2 → ℝ} (hθ : lg00IsInitAngle θ) {ρd : InitAngleData}
    (hρ : checkRhoEncl ρd = true) (c : TorusCertificate 2 α) :
    Mem ((c.K (realInclusion 2 θ)).2 0) (actBallAt c ρd) := by
  have e : (c.K (realInclusion 2 θ)).2 0 =
      realComp 2 (c.emb.actionDeg.getD 0 0) c.emb.action[0]? (realInclusion 2 θ) := rfl
  rw [e]
  unfold actBallAt compBallAt realComp
  cases c.emb.action[0]? with
  | none =>
    simp only [Option.map_none, Option.getD_none, mul_zero]
    unfold Mem
    simp only [CC.toC, LawfulCertArith.val_ofInt, Int.cast_zero]
    simp [Complex.ext_iff]
  | some P =>
    simp only [Option.map_some, Option.getD_some]
    have hpi := mem_piPowBall (α := α) (c.emb.actionDeg.getD 0 0)
    have h := mem_times hpi (mem_polyBallAt hθ hρ P)
    have e2 : (((2 * Real.pi) ^ (c.emb.actionDeg.getD 0 0) : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ)) ^ (c.emb.actionDeg.getD 0 0) := by push_cast; ring
    rwa [e2] at h

theorem re_le_of_mem {w : ℂ} {b : CertBall α} (h : Mem w b) : w.re ≤ val (upAdd b.c.re b.r) := by
  have h1 := (Complex.re_le_norm (w - b.c.toC)).trans h
  have h2 := LawfulCertArith.upAdd_ge b.c.re b.r
  simp only [Complex.sub_re, CC.toC] at h1
  linarith

theorem le_re_of_mem {w : ℂ} {b : CertBall α} (h : Mem w b) :
    val (neg (upAdd (neg b.c.re) b.r)) ≤ w.re := by
  have h1 := (neg_le_abs (w - b.c.toC).re).trans
    ((Complex.abs_re_le_norm (w - b.c.toC)).trans h)
  have h2 := LawfulCertArith.upAdd_ge (neg b.c.re) b.r
  rw [LawfulCertArith.val_neg] at h2 ⊢
  simp only [Complex.sub_re, CC.toC] at h1
  linarith

/-- **TF7 for the lower torus.** -/
theorem checkSepLower_sound {c : TorusCertificate 2 α} {ρd : InitAngleData} {Ahat : ℚ}
    (h : checkSepLower c ρd Ahat = true) :
    ∀ θ, lg00IsInitAngle θ → ((c.K (realInclusion 2 θ)).2 0).re ≤ Ahat := by
  intro θ hθ
  simp only [checkSepLower, Bool.and_eq_true] at h
  exact (re_le_of_mem (mem_actBallAt hθ h.1 c)).trans
    ((LawfulCertArith.ble_sound _ _ h.2).trans (LawfulCertArith.ofRatDown_le Ahat))

/-- **TF7 for the upper torus.** -/
theorem checkSepUpper_sound {c : TorusCertificate 2 α} {ρd : InitAngleData} {Acheck : ℚ}
    (h : checkSepUpper c ρd Acheck = true) :
    ∀ θ, lg00IsInitAngle θ → (Acheck : ℝ) ≤ ((c.K (realInclusion 2 θ)).2 0).re := by
  intro θ hθ
  simp only [checkSepUpper, Bool.and_eq_true] at h
  exact (LawfulCertArith.ofRatUp_ge Acheck).trans ((LawfulCertArith.ble_sound _ _ h.2).trans
    (le_re_of_mem (mem_actBallAt hθ h.1 c)))

end Sound

end LG00.Confinement
