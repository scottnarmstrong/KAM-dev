/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.Kernel.Stage
public import KAM.CertificateSharp.Kernel.SegDefs

/-!
# LG00-CERT: matrix stages from memoized products

A matrix-product stage `modelMatMul W cfg pe key r m c A B` of the landed torsion check, one entry at
a time: `matMulEntry_eq_of_list` gives an entry from its `m` memoized products and one kernel run
of the balanced sum; the stage follows from its entries by the landed `modelMatMul_eq_of_entries`.
`forall_lt_one`, `forall_lt_two` and `forall_lt_four` assemble the per-index facts.
Computation-only: no landed definition changes.
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp CertArith

theorem forall_lt_one {P : ℕ → Prop} (h₀ : P 0) : ∀ k < 1, P k := by
  intro k hk
  obtain rfl : k = 0 := by omega
  exact h₀

theorem forall_lt_two {P : ℕ → Prop} (h₀ : P 0) (h₁ : P 1) : ∀ k < 2, P k := by
  intro k hk
  match k, hk with
  | 0, _ => exact h₀
  | 1, _ => exact h₁

theorem forall_lt_four {P : ℕ → Prop} (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) (h₃ : P 3) :
    ∀ k < 4, P k := by
  intro k hk
  match k, hk with
  | 0, _ => exact h₀
  | 1, _ => exact h₁
  | 2, _ => exact h₂
  | 3, _ => exact h₃

variable {α : Type} [CertArith α]

theorem ofFn_getD_eq {ps : List (CertModel α)} {m : ℕ} (hlen : ps.length = m) :
    List.ofFn (fun k : Fin m => ps.getD k.val zeroModel) = ps := by
  subst hlen
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.getD_eq_getElem?_getD]

/-- **An entry of a matrix-product stage** from its `m` products `ps` and the balanced sum `E`. -/
theorem matMulEntry_eq_of_list [DecidableEq α] {W : CertWeight} {cfg : ModelConfig α}
    {pe : PiEnclosure α} {key : ProductKey} {m : ℕ} {A B : ModelMatrix α} {i j : ℕ}
    {ps : List (CertModel α)} {E : CertModel α} (hlen : ps.length = m)
    (h : ∀ k < m, CertModel.mul W cfg (key ++ [i, j, k]) (modelMatrixEntry A i k)
      (modelMatrixEntry B k j) = ps.getD k zeroModel)
    (hE : (CertModel.toDeg W pe 0 (modelSum W pe ps)).segBeq E = true) :
    matMulEntry W cfg pe key m A B i j = E := by
  rw [matMulEntry_eq_of_products W cfg pe key m A B i j h, ofFn_getD_eq hlen]
  exact CertModel.eq_of_segBeq hE

/-- Equality of lists of models (tail-recursive, by `CertModel.segBeq`). -/
def modelsBeq [DecidableEq α] : List (CertModel α) → List (CertModel α) → Bool
  | [], [] => true
  | a :: as, b :: bs => a.segBeq b && modelsBeq as bs
  | _, _ => false

omit [CertArith α] in
theorem eq_of_modelsBeq [DecidableEq α] :
    ∀ {l l' : List (CertModel α)}, modelsBeq l l' = true → l = l'
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [modelsBeq, Bool.and_eq_true] at h
    rw [CertModel.eq_of_segBeq h.1, eq_of_modelsBeq h.2]
  | [], _ :: _, h => absurd h (by simp [modelsBeq])
  | _ :: _, [], h => absurd h (by simp [modelsBeq])

end KAM.LG00Cert
