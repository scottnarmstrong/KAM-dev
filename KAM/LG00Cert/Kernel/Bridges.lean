/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.Certificate.Defs
public import KAM.CertificateSharp.V2.HamClaim

/-!
# LG00-CERT: the disc-pass bridges

`checkHamBounds` and `checkHamClaim` from the jet bridge `c.ham.jet = J` (SO-CSPLIT mechanism M0) and the
disc pass of the literal jet `J`: the kernel then never compiles the jet again (SO-CSPLIT's optional item O4).
Computation-only: each is an unfolding of the landed body followed by a rewrite.
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp.V2

variable {n : ℕ} {α : Type} [CertArith α]

theorem checkHamBounds_of_jet {c : TorusCertificate n α} {J : HamJet} (hjet : c.ham.jet = J)
    (h : (match J.prog.balls n c.weightH c.centre c.radius c.expOrder with
      | some bs => hamBoundsOk (n + n) J bs c.params.M
      | none => false) = true) : checkHamBounds c = true := by
  unfold checkHamBounds
  rw [hjet]
  exact h

omit [CertArith α] in
theorem checkHamClaim_of_jet {c : TorusCertificate n α} {J : HamJet} {R : RefClaim}
    (hjet : c.ham.jet = J)
    (h : (match J.prog.balls n c.weightH c.centre c.radius c.expOrder with
      | some bs => hamClaimOk (n + n) J bs R
      | none => false) = true) : checkHamClaim c R = true := by
  unfold checkHamClaim
  rw [hjet]
  exact h

/-! ### The bound sums in parts

`hamBoundsOk` and `hamClaimOk` read about a hundred slots of a list of thousands of balls; the
kernel's cost grows with the number of reads, so the conjuncts (and the rows of the third
derivatives) are decided in separate theorems. -/

theorem all_range_of_forall {f : ℕ → Bool} {m : ℕ} (h : ∀ a < m, f a = true) :
    (List.range m).all f = true := by
  simp only [List.all_eq_true, List.mem_range]
  exact h

theorem hamBoundsOk_of_parts {m : ℕ} {J : HamJet} {bs : List (CC ℚ × ℚ)} {M : ℚ}
    (h₁ : decide (sumRangeQ m (fun a => slotMagQ bs (J.d1.getD a 0)) ≤ M) = true)
    (h₂ : (List.range m).all (fun a => decide (slotMagQ bs (J.d1.getD a 0) ≤ M)) = true)
    (h₃ : (List.range m).all (fun a =>
      decide (sumRangeQ m (fun b => slotMagQ bs ((J.d2.getD a []).getD b 0)) ≤ M)) = true)
    (h₄ : ∀ a < m, decide (sumRangeQ m (fun b => sumRangeQ m (fun e =>
      slotMagQ bs (((J.d3.getD a []).getD b []).getD e 0))) ≤ M) = true)
    (h₅ : decide (sumRangeQ m (fun a => sumRangeQ m (fun b =>
      slotMagQ bs ((J.d2.getD a []).getD b 0))) ≤ M) = true) :
    hamBoundsOk m J bs M = true := by
  unfold hamBoundsOk
  rw [h₁, h₂, h₃, all_range_of_forall h₄, h₅]
  rfl

theorem hamClaimOk_of_parts {m : ℕ} {J : HamJet} {bs : List (CC ℚ × ℚ)} {R : RefClaim}
    (h₁ : decide (sumRangeQ m (fun a => slotMagQ bs (J.d1.getD a 0)) ≤ R.dh) = true)
    (h₂ : (List.range m).all (fun a =>
      decide (sumRangeQ m (fun b => slotMagQ bs ((J.d2.getD a []).getD b 0)) ≤ R.dx)) = true)
    (h₃ : ∀ a < m, decide (sumRangeQ m (fun b => sumRangeQ m (fun e =>
      slotMagQ bs (((J.d3.getD a []).getD b []).getD e 0))) ≤ R.d2x) = true)
    (h₄ : decide (sumRangeQ m (fun a => sumRangeQ m (fun b =>
      slotMagQ bs ((J.d2.getD a []).getD b 0))) ≤ R.d2h) = true) :
    hamClaimOk m J bs R = true := by
  unfold hamClaimOk
  rw [h₁, h₂, all_range_of_forall h₃, h₄]
  rfl

end KAM.LG00Cert
