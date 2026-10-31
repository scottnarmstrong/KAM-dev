/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.V2.RefinedFacts
public import KAM.CertificateSharp.Frame.Majorants

/-!
# The frame bounds used by route B

Route B needs the tangent and normal majorants, but no sup majorant of the torsion.
The base certificate still checks invertibility of the averaged extended torsion;
this module does not replace that check.
-/

@[expose] public section

namespace KAM.CertificateSharp.V2

open KAM KAM.Torus KAM.Certificate CertArith

variable {n : ℕ} {α : Type} [CertArith α]

/-- The three frame majorants consumed by the refined route-B theorem. -/
structure FrameFactsB (c : TorusCertificate n α) (R : RefClaim) : Prop where
  bL : ∀ θ ∈ complexStrip n c.params.rho, ∀ j : Fin n,
    ∑ r : Fin n ⊕ Fin n, ‖tangentMat c.K θ r j‖ ≤ R.bL
  bN : ∀ θ ∈ complexStrip n c.params.rho, ∀ r : Fin n ⊕ Fin n,
    ∑ j : Fin n, ‖normalMat c.K θ r j‖ ≤ R.bN
  bNt : ∀ θ ∈ complexStrip n c.params.rho, ∀ j : Fin n,
    ∑ r : Fin n ⊕ Fin n, ‖normalMat c.K θ r j‖ ≤ R.bNt

/-- Compatibility with the stronger frame contract used by route A. -/
theorem FrameFacts.toFrameFactsB {c : TorusCertificate n α} {R : RefClaim}
    {ωstar : Fin n → ℝ} (h : FrameFacts c R ωstar) : FrameFactsB c R :=
  ⟨h.bL, h.bN, h.bNt⟩

/-- Check the tangent and normal bounds; no torsion model is constructed here. -/
def checkFrameB (c : TorusCertificate n α) (R : RefClaim) : Bool :=
  checkFrameL c R.bL && checkFrameN c R.bN R.bNt

/-- Soundness of the three frame checks, using the static and Gram contracts. -/
theorem checkFrameB_sound [LawfulCertArith α] {c : TorusCertificate n α} {R : RefClaim}
    (hs : checkStatic c = true) (h : checkFrameB c R = true) : FrameFactsB c R := by
  have S := checkStatic_sound hs
  have hn : 1 ≤ n := le_trans (by norm_num) S.hn
  have hstrip : ∀ θ ∈ complexStrip n c.params.rho, θ ∈ complexStrip n c.weight.rho := by
    intro θ hθ
    rw [S.hrho]
    exact hθ
  simp only [checkFrameB, Bool.and_eq_true] at h
  obtain ⟨hL, hN⟩ := h
  have hdb : ∀ x : ℚ, val (ofRatDown x : α) ≤ x := fun x => LawfulCertArith.ofRatDown_le x
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ j
    unfold checkFrameL at hL
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at hL
    exact (col_sum_le (N' := c.expOrder) (dkModels_encloses (n := n) S.hW S.hpe c.emb) S.hW
      (hstrip θ hθ) j (hL j)).trans (hdb R.bL)
  · intro θ hθ r
    unfold checkFrameN frameGram at hN
    split at hN
    · rename_i δβ hG
      split at hN
      · rename_i eps heps
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hN
        have hM := frameNModels_encloses hn S.hW c.emb c.gramInv c.cfgLow S.hpe hG heps
        have hb := row_sum_le (N' := c.expOrder) hM S.hW (hstrip θ hθ) r hN.1
        have e : normalMat c.K θ = omegaZeroMatrix n * (tangentMat (c.emb.eval n) θ *
            (gramMatrix (c.emb.eval n) θ)⁻¹) := by
          simp only [normalMat, TorusCertificate.K, Matrix.mul_assoc]
        rw [e]
        exact hb.trans (hdb R.bN)
      · exact absurd hN (by simp)
    · exact absurd hN (by simp)
  · intro θ hθ j
    unfold checkFrameN frameGram at hN
    split at hN
    · rename_i δβ hG
      split at hN
      · rename_i eps heps
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hN
        have hM := frameNModels_encloses hn S.hW c.emb c.gramInv c.cfgLow S.hpe hG heps
        have hb := col_sum_le (N' := c.expOrder) hM S.hW (hstrip θ hθ) j (hN.2 j)
        have e : normalMat c.K θ = omegaZeroMatrix n * (tangentMat (c.emb.eval n) θ *
            (gramMatrix (c.emb.eval n) θ)⁻¹) := by
          simp only [normalMat, TorusCertificate.K, Matrix.mul_assoc]
        rw [e]
        exact hb.trans (hdb R.bNt)
      · exact absurd hN (by simp)
    · exact absurd hN (by simp)

end KAM.CertificateSharp.V2

end
