/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.Certificate.Embedding
public import KAM.Certificate.Arith.BalancedSum
public import KAM.Certificate.Arith.Roots
public import KAM.Certificate.Expr.Ball
public import KAM.Strip.FourierSeries
public import KAM.Fourier.Derivative
public import KAM.Strip.Analytic

/-!
# LG00-CONF: real-torus bounds of certificate Fourier data

No certificate-specific data. For real Fourier data `P : CertRealPoly α`
(`P(θ) = a₀ + Σ_{(k, c) ∈ half} (c χ_k(θ) + c̄ χ_{−k}(θ))`), at **real** angles every character has
modulus `1`, so (no strip weight `e^{2π|k|ρ}`):

* `norm_eval_real_le`: `|P(x)| ≤ |a₀| + Σ 2|c|` (`polyMagUp`, a backend upper bound);
* `norm_fderiv_eval_real_le`: `‖DP(x)‖ ≤ 2π Σ 2|c| |k|₁` (`polyDerivUp`).

For an embedding component `(2π)^d P` (`KAM.Certificate.realComp`) the same bounds hold with the
factor `ballPiHi d ≥ (2π)^d` (`norm_realComp_real_le`, `norm_fderiv_realComp_real_le`).
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM KAM.Certificate CertArith

variable {α : Type} [CertArith α] {n : ℕ}

/-- `|k|₁` of a key over its first `n` entries. -/
def keyAbsQ (n : ℕ) (k : CertKey) : ℚ :=
  ((List.finRange n).map fun i => (|k.getD i.val 0| : ℚ)).sum

theorem modeSize_certKeyFun (k : CertKey) :
    Fourier.modeSize (certKeyFun n k) = (keyAbsQ n k : ℝ) := by
  rw [keyAbsQ, ← Fin.sum_univ_def, Fourier.modeSize, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [certKeyFun]

theorem keyAbsQ_nonneg (k : CertKey) : 0 ≤ keyAbsQ n k := by
  rw [keyAbsQ, ← Fin.sum_univ_def]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- An upper bound of `|a₀| + Σ 2|c|` (the sup of `|P|` on real angles). -/
def polyMagUp (P : CertRealPoly α) : α :=
  upAdd (abs P.zero) (sumUp (fun t => upMul (ofRatUp 2) t.2.normUp) P.half)

/-- An upper bound of `Σ 2|c| |k|₁` (the sup of `‖DP‖/(2π)` on real angles). -/
def polyDerivUp (n : ℕ) (P : CertRealPoly α) : α :=
  sumUp (fun t => upMul (ofRatUp (2 * keyAbsQ n t.1)) t.2.normUp) P.half

/-- `polyMagUp` of optional data (`0` if missing). -/
def optMagUp : Option (CertRealPoly α) → α
  | none => ofInt 0
  | some P => polyMagUp P

/-- `polyDerivUp` of optional data (`0` if missing). -/
def optDerivUp (n : ℕ) : Option (CertRealPoly α) → α
  | none => ofInt 0
  | some P => polyDerivUp n P

section Deriv

/-- The derivative of one real pair `c χ_k + c̄ χ_{-k}`. -/
def pairDeriv (k : Fin n → ℤ) (c : ℂ) (θ : Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  c • (character k θ • ((2 * Real.pi * Complex.I : ℂ) • modeForm k)) +
    (starRingEnd ℂ) c • (character (-k) θ • ((2 * Real.pi * Complex.I : ℂ) • modeForm (-k)))

theorem hasFDerivAt_pair (k : Fin n → ℤ) (c : ℂ) (θ : Fin n → ℂ) :
    HasFDerivAt (fun θ => c * character k θ + (starRingEnd ℂ) c * character (-k) θ)
      (pairDeriv k c θ) θ :=
  ((hasFDerivAt_character k θ).const_mul c).add ((hasFDerivAt_character (-k) θ).const_mul _)

theorem modeSize_neg (k : Fin n → ℤ) : Fourier.modeSize (-k) = Fourier.modeSize k := by
  simp [Fourier.modeSize]

theorem norm_pairDeriv_real_le (k : Fin n → ℤ) (c : ℂ) (x : Fin n → ℝ) :
    ‖pairDeriv k c (realInclusion n x)‖ ≤ 2 * Real.pi * (2 * ‖c‖ * Fourier.modeSize k) := by
  have hx : realInclusion n x = fun i => (x i : ℂ) := rfl
  have h2pi : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  have hterm (m : Fin n → ℤ) (d : ℂ) (hd : ‖d‖ = ‖c‖) :
      ‖d • (character m (realInclusion n x) • ((2 * Real.pi * Complex.I : ℂ) • modeForm m))‖ ≤
        ‖c‖ * (2 * Real.pi * Fourier.modeSize m) := by
    rw [norm_smul, norm_smul, norm_smul, hx, norm_character_real, h2pi, hd, one_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_modeForm_le m)
      (by positivity)) (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  have h1 := hterm k c rfl
  have h2 := hterm (-k) ((starRingEnd ℂ) c) (Complex.norm_conj c)
  rw [modeSize_neg] at h2
  linarith

/-- The derivative of real Fourier data. -/
def polyDeriv (n : ℕ) (P : CertRealPoly α) (θ : Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  (P.half.map fun t => pairDeriv (certKeyFun n t.1) t.2.toC θ).sum

theorem hasFDerivAt_eval (P : CertRealPoly α) (θ : Fin n → ℂ) :
    HasFDerivAt (P.eval n) (polyDeriv n P θ) θ := by
  unfold CertRealPoly.eval polyDeriv
  have hsum : ∀ L : List (CertKey × CC α), HasFDerivAt
      (fun θ => (L.map fun t => t.2.toC * character (certKeyFun n t.1) θ +
        (starRingEnd ℂ) t.2.toC * character (-certKeyFun n t.1) θ).sum)
      (L.map fun t => pairDeriv (certKeyFun n t.1) t.2.toC θ).sum θ := by
    intro L
    induction L with
    | nil => simpa using hasFDerivAt_const (0 : ℂ) θ
    | cons t L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hasFDerivAt_pair _ _ θ).add ih
  simpa using (hsum P.half).const_add (val P.zero : ℂ)

end Deriv

section Lawful

variable [LawfulCertArith α]

theorem norm_list_sum_le {ι : Type} (L : List ι) (f : ι → ℂ) :
    ‖(L.map f).sum‖ ≤ (L.map fun i => ‖f i‖).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

theorem list_sum_le_of_le {ι : Type} (L : List ι) {f g : ι → ℝ} (h : ∀ i ∈ L, f i ≤ g i) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

/-- `2 x ≤ val (upMul (ofRatUp 2) a)` for `x ≤ val a`, `0 ≤ x`. -/
theorem two_mul_le_upMul {a : α} {x : ℝ} (hx : 0 ≤ x) (ha : x ≤ val a) :
    2 * x ≤ val (upMul (ofRatUp (2 : ℚ)) a) := by
  have h2 := LawfulCertArith.ofRatUp_ge (α := α) (2 : ℚ)
  have hm := LawfulCertArith.upMul_ge (ofRatUp (2 : ℚ)) a (by push_cast at h2; linarith)
    (hx.trans ha)
  push_cast at h2
  nlinarith

/-- **The sup of real Fourier data on real angles.** -/
theorem norm_eval_real_le (P : CertRealPoly α) (x : Fin n → ℝ) :
    ‖P.eval n (realInclusion n x)‖ ≤ val (polyMagUp P) := by
  have hx : realInclusion n x = fun i => (x i : ℂ) := rfl
  unfold CertRealPoly.eval polyMagUp
  refine (norm_add_le _ _).trans ?_
  refine le_trans ?_ (LawfulCertArith.upAdd_ge _ _)
  rw [LawfulCertArith.val_abs, Complex.norm_real, Real.norm_eq_abs]
  refine add_le_add le_rfl ?_
  refine (norm_list_sum_le _ _).trans ((list_sum_le_of_le P.half fun t _ => ?_).trans
    (sumUp_ge _ _))
  have h1 : ‖t.2.toC * character (certKeyFun n t.1) (realInclusion n x) +
      (starRingEnd ℂ) t.2.toC * character (-certKeyFun n t.1) (realInclusion n x)‖ ≤
        2 * ‖t.2.toC‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hx, norm_character_real, norm_character_real, Complex.norm_conj]
    ring_nf
    exact le_rfl
  exact h1.trans (two_mul_le_upMul (norm_nonneg _) (CC.norm_le_normUp _))

/-- **The derivative of real Fourier data on real angles.** -/
theorem norm_fderiv_eval_real_le (P : CertRealPoly α) (x : Fin n → ℝ) :
    ‖fderiv ℂ (P.eval n) (realInclusion n x)‖ ≤ 2 * Real.pi * val (polyDerivUp n P) := by
  rw [(hasFDerivAt_eval P _).fderiv, polyDeriv]
  have hL : ∀ L : List (CertKey × CC α),
      ‖(L.map fun t => pairDeriv (certKeyFun n t.1) t.2.toC (realInclusion n x)).sum‖ ≤
        2 * Real.pi * (L.map fun t => 2 * ‖t.2.toC‖ * (keyAbsQ n t.1 : ℝ)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons t L ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ih)
      have := norm_pairDeriv_real_le (certKeyFun n t.1) t.2.toC x
      rwa [modeSize_certKeyFun] at this
  refine (hL P.half).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (list_sum_le_of_le P.half fun t _ => ?_).trans (sumUp_ge _ _)
  have hk := keyAbsQ_nonneg (n := n) t.1
  have h2 := LawfulCertArith.ofRatUp_ge (α := α) (2 * keyAbsQ n t.1)
  have hn := CC.norm_le_normUp t.2
  have hm := LawfulCertArith.upMul_ge (ofRatUp (2 * keyAbsQ n t.1)) t.2.normUp
    ((by positivity : (0 : ℝ) ≤ ((2 * keyAbsQ n t.1 : ℚ) : ℝ)).trans h2) (CC.normUp_nonneg _)
  push_cast at h2
  have hk' : (0 : ℝ) ≤ keyAbsQ n t.1 := by exact_mod_cast hk
  calc 2 * ‖t.2.toC‖ * (keyAbsQ n t.1 : ℝ) = (2 * (keyAbsQ n t.1 : ℝ)) * ‖t.2.toC‖ := by ring
    _ ≤ val (ofRatUp (2 * keyAbsQ n t.1)) * val t.2.normUp :=
        mul_le_mul h2 hn (norm_nonneg _) ((by positivity : (0 : ℝ) ≤ 2 * keyAbsQ n t.1).trans h2)
    _ ≤ _ := hm

/-! ### Components `(2π)^d P` -/

theorem ballPiHi_pos (d : ℤ) : 0 < (ballPiHi d : ℝ) :=
  lt_of_lt_of_le (zpow_pos (by positivity) d) (ball_two_pi_zpow_mem d).2

theorem optMagUp_nonneg (P : Option (CertRealPoly α)) : 0 ≤ val (optMagUp P) := by
  cases P with
  | none => simp [optMagUp, LawfulCertArith.val_ofInt]
  | some P => exact (norm_nonneg _).trans (norm_eval_real_le (n := 1) P 0)

theorem optDerivUp_nonneg (P : Option (CertRealPoly α)) : 0 ≤ val (optDerivUp n P) := by
  cases P with
  | none => simp [optDerivUp, LawfulCertArith.val_ofInt]
  | some P =>
    have h := (norm_nonneg _).trans (norm_fderiv_eval_real_le (n := n) P 0)
    exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 2 * Real.pi)).mp h

/-- **The sup of an embedding component on real angles.** -/
theorem norm_realComp_real_le (d : ℤ) (P : Option (CertRealPoly α)) (x : Fin n → ℝ) :
    ‖realComp n d P (realInclusion n x)‖ ≤ (ballPiHi d : ℝ) * val (optMagUp P) := by
  have h2 := (ball_two_pi_zpow_mem d).2
  have hpi : ‖(2 * (Real.pi : ℂ)) ^ d‖ = (2 * Real.pi) ^ d := by
    rw [norm_zpow]; congr 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; norm_num
  unfold realComp
  rw [norm_mul, hpi]
  cases P with
  | none => simp [optMagUp, LawfulCertArith.val_ofInt]
  | some P =>
    simp only [Option.map_some, Option.getD_some, optMagUp]
    exact mul_le_mul h2 (norm_eval_real_le P x) (norm_nonneg _) (ballPiHi_pos d).le

omit [LawfulCertArith α] in
theorem hasFDerivAt_realComp (d : ℤ) (P : Option (CertRealPoly α)) (θ : Fin n → ℂ) :
    HasFDerivAt (realComp n d P)
      ((2 * (Real.pi : ℂ)) ^ d • (P.map fun P => polyDeriv n P θ).getD 0) θ := by
  cases P with
  | none =>
    have e : realComp n d (none : Option (CertRealPoly α)) = fun _ => 0 := by
      funext θ; simp [realComp]
    have h0 : (2 * (Real.pi : ℂ)) ^ d •
        ((none : Option (CertRealPoly α)).map fun P => polyDeriv n P θ).getD 0 =
          (0 : (Fin n → ℂ) →L[ℂ] ℂ) := by
      simp only [Option.map_none, Option.getD_none]
      exact smul_zero (A := (Fin n → ℂ) →L[ℂ] ℂ) ((2 * (Real.pi : ℂ)) ^ d)
    rw [e, h0]
    exact hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) θ
  | some P =>
    have e : realComp n d (some P) = fun θ => (2 * (Real.pi : ℂ)) ^ d * P.eval n θ := by
      funext θ; simp [realComp]
    rw [e]
    simpa using (hasFDerivAt_eval P θ).const_mul ((2 * (Real.pi : ℂ)) ^ d)

/-- **The derivative of an embedding component on real angles.** -/
theorem norm_fderiv_realComp_real_le (d : ℤ) (P : Option (CertRealPoly α)) (x : Fin n → ℝ) :
    ‖fderiv ℂ (realComp n d P) (realInclusion n x)‖ ≤
      (ballPiHi d : ℝ) * (2 * Real.pi * val (optDerivUp n P)) := by
  have h2 := (ball_two_pi_zpow_mem d).2
  have hpi : ‖(2 * (Real.pi : ℂ)) ^ d‖ = (2 * Real.pi) ^ d := by
    rw [norm_zpow]; congr 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; norm_num
  rw [(hasFDerivAt_realComp d P _).fderiv, norm_smul, hpi]
  cases P with
  | none =>
    simp only [Option.map_none, Option.getD_none, norm_zero, mul_zero, optDerivUp,
      LawfulCertArith.val_ofInt, Int.cast_zero]
    rfl
  | some P =>
    simp only [Option.map_some, Option.getD_some, optDerivUp]
    have hP := norm_fderiv_eval_real_le P x
    rw [(hasFDerivAt_eval P _).fderiv] at hP
    exact mul_le_mul h2 hP (norm_nonneg _) (ballPiHi_pos d).le

end Lawful

end LG00.Confinement
