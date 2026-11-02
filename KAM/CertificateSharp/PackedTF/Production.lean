/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.Assembly

/-!
# The production assembly: per-coefficient facts into the cell's quantified conjuncts

The production theorem of a cell (`scripts/packed_tf/production.py`) proves `pairCellOk … D = true`
by `pairCellOk_of` from the probes' theorems, one per conjunct and coefficient, each stated at the
named node constants of the cell's data modules (PREVIEW-PACKEDTF-1 K3). The conjuncts quantified
over the coefficients `∀ k < M, p k` are built from the per-coefficient facts by `forall_lt_succ`,
`M` nested steps with no case analysis: each fact `p k` is checked against the probe's statement by
unfolding the data's index functions at the literal `k` only.
-/

@[expose] public section

namespace KAM.CertificateSharp.PackedTF

theorem forall_lt_zero (p : ℕ → Prop) : ∀ k < 0, p k := fun k hk => absurd hk (Nat.not_lt_zero k)

/-- One more coefficient: `p M` and `∀ k < M, p k` give `∀ k < M + 1, p k`. -/
theorem forall_lt_succ {p : ℕ → Prop} {M : ℕ} (hM : p M) (h : ∀ k < M, p k) :
    ∀ k < M + 1, p k := fun k hk => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
  · exact h k hk
  · exact hM

end KAM.CertificateSharp.PackedTF
