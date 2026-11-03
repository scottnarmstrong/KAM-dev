/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.MajorMul
public import KAM.CertificateSharp.PackedTF.TrigPoly
public import KAM.CertificateSharp.PackedTF.ModelS

/-!
# Pinned polynomials as Fourier-majorant models (HD-RUNG2, M1)

* `FMaj.ofTrig`: a finite trigonometric polynomial in `θ` whose coefficients are bounded on the
  real cell is an `FMaj` remainder: the window modes per mode, the rest as an `ℓ¹` part.
* `pinCoef`, `absAll`, `PinSupp`: the Fourier coefficients of the pinned coefficient functions,
  their absolute array, their support on the box (v4 of `HD-RUNG2.md`).
* `FMaj.ofPin`: the pinned polynomial `pinPoly x` itself, with per-mode part `absAll x` on the
  box and no `ℓ¹` part.
-/

@[expose] public section

noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Certificate KAM.CertificateSharp.Packed KAM.Fourier

variable {n d : ℕ}

/-! ### Finite trigonometric polynomials with bounded coefficients -/

/-- **A trigonometric polynomial with bounded coefficients**, split at the window `win`: the
window modes per mode (`β`), the others as an `ℓ¹` part of weighted mass `Σ_{T ∖ win} wt β`. -/
theorem FMaj.ofTrig {q : ℕ} {win T : Finset (Fin n → ℤ)} {β : (Fin n → ℤ) → ℝ}
    {F : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (C : (Fin n → ℤ) → (Fin d → ℝ) → ℂ)
    (hF : ∀ t : Fin n → ℝ, ∀ v ∈ realCell d,
      F (rθ t) (ru v) = ∑ k ∈ T, C k v * character k (rθ t))
    (hC : ∀ k ∈ T, ∀ v ∈ realCell d, ‖C k v‖ ≤ β k) :
    FMaj n d q win (fun k => if k ∈ T then β k else 0)
      (∑ k ∈ T \ win, polyWt q k * β k) F := by
  classical
  have hb_supp : ∀ v, ∀ k ∉ T \ win,
      (if k ∉ win ∧ k ∈ T then C k v else 0) = 0 := fun v k hk => by
    split_ifs with h
    · exact absurd (Finset.mem_sdiff.mpr ⟨h.2, h.1⟩) hk
    · rfl
  refine ⟨fun k v => if k ∈ win ∧ k ∈ T then C k v else 0,
    fun k v => if k ∉ win ∧ k ∈ T then C k v else 0,
    fun v _ k hk => by simp [hk], fun v _ => summableW_of_support (hb_supp v),
    fun t v hv => ?_, fun k hk v hv => ?_, fun v hv => ?_⟩
  · rw [hF t v hv, fourierSum, tsum_eq_sum (s := T) fun k hk => by simp [hk]]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases hw : k ∈ win <;> simp [hk, hw]
  · show ‖if k ∈ win ∧ k ∈ T then C k v else 0‖ ≤ if k ∈ T then β k else 0
    by_cases hT : k ∈ T
    · simp only [hk, hT, and_self, ite_true]; exact hC k hT v hv
    · simp [hT]
  · refine (wNorm_le_wl1 (hb_supp v) (fun k hk => ?_)).trans (le_of_eq rfl)
    have h1 := (Finset.mem_sdiff.mp hk).1
    have h2 := (Finset.mem_sdiff.mp hk).2
    simp only [h1, h2, not_false_eq_true, and_self, ite_true]
    exact hC k h1 v hv

/-! ### The pinned coefficient functions -/

/-- The `i`-th pinned coefficient function. -/
def pinFun (jb : JBook) (x : ℕ → PC) (i : ℕ) : (Fin n → ℂ) → ℂ :=
  fun θ => pcFun jb.Lb n (x i) θ / 2 ^ jb.P

/-- Its real-torus Fourier coefficient at `k`. -/
def pinCoef (jb : JBook) (x : ℕ → PC) (i : ℕ) (k : Fin n → ℤ) : ℂ :=
  torusCoeff (fun t : Fin n → ℝ => pinFun jb x i (fun j => (t j : ℂ))) k

/-- `|A|(k) = Σ_{i<M} |x̂_i(k)|`. -/
def absAll (jb : JBook) (M : ℕ) (x : ℕ → PC) (k : Fin n → ℤ) : ℝ :=
  ∑ i ∈ Finset.range M, ‖pinCoef jb x i k‖

/-- The pins vanish off the box `Bx`. -/
def PinSupp (jb : JBook) (M : ℕ) (x : ℕ → PC) (Bx : Finset (Fin n → ℤ)) : Prop :=
  ∀ i < M, ∀ k ∉ Bx, pinCoef (n := n) jb x i k = 0

/-- Restriction of a trigonometric polynomial to a key set off which its coefficients vanish. -/
theorem IsTrig.restrict {F : (Fin n → ℂ) → ℂ} {S S' : Finset (Fin n → ℤ)} {c : (Fin n → ℤ) → ℂ}
    (h : IsTrig F S c) (h' : ∀ k ∉ S', c k = 0) : IsTrig F S' c := by
  classical
  refine ⟨h', fun θ => ?_⟩
  have e1 : ∑ k ∈ S, c k * character k θ = ∑ k ∈ S ∪ S', c k * character k θ :=
    Finset.sum_subset Finset.subset_union_left fun k _ hk => by simp [h.1 k hk]
  have e2 : ∑ k ∈ S', c k * character k θ = ∑ k ∈ S ∪ S', c k * character k θ :=
    Finset.sum_subset Finset.subset_union_right fun k _ hk => by simp [h' k hk]
  rw [h.2 θ, e1, ← e2]

/-- A pinned coefficient function is the trigonometric polynomial of its coefficients on the
box. -/
theorem isTrig_pinFun {jb : JBook} {M : ℕ} {x : ℕ → PC} {Bx : Finset (Fin n → ℤ)}
    (hS : PinSupp jb M x Bx) {i : ℕ} (hi : i < M) :
    IsTrig (pinFun (n := n) jb x i) Bx (pinCoef jb x i) := by
  have h0 := (isTrig_pcFun (n := n) jb.Lb (x i)).const_mul ((2 : ℂ) ^ jb.P)⁻¹
  have hT : IsTrig (pinFun (n := n) jb x i) _ _ :=
    ⟨h0.1, fun θ => by rw [pinFun, div_eq_inv_mul]; exact h0.2 θ⟩
  have hc : (fun k => pinCoef (n := n) jb x i k) = _ := funext fun k => hT.torusCoeff_eq k
  rw [← hc] at hT
  exact hT.restrict (hS i hi)

/-- **The pinned polynomial** as a Fourier-majorant model: per-mode part `absAll x` on the box,
no `ℓ¹` part. -/
theorem FMaj.ofPin {q : ℕ} {jb : JBook} {M : ℕ} {mons : ℕ → List ℕ} {x : ℕ → PC}
    {Bx : Finset (Fin n → ℤ)} (hS : PinSupp jb M x Bx) :
    FMaj n d q Bx (fun k => if k ∈ Bx then absAll jb M x k else 0) 0
      (pinPoly (d := d) n jb M mons x) := by
  have h := FMaj.ofTrig (n := n) (d := d) (q := q) (win := Bx) (T := Bx)
    (β := absAll jb M x) (F := pinPoly (d := d) n jb M mons x)
    (fun k v => ∑ i ∈ Finset.range M, pinCoef jb x i k * monoVal (mons i) (ru v))
    (fun t v _ => ?_) (fun k _ v hv => ?_)
  · simpa using h
  · rw [pinPoly, tfPoly]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show (pcFun jb.Lb n (x i) (rθ t) / 2 ^ jb.P) = pinFun jb x i (rθ t) from rfl,
      (isTrig_pinFun hS (Finset.mem_range.mp hi)).2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    have hu : ru v ∈ polyDisc d 1 := fun j => by
      simpa [ru, Complex.norm_real, Real.norm_eq_abs] using hv j
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monoVal_le_one hu (mons i)))

end KAM.CertificateSharp.PackedTF
