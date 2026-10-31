/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.Kernel.Stage
public import KAM.CertificateSharp.Kernel.SegDefs

/-!
# LG00-CERT: the Gram check at `n = 2` from memoized products

The landed `gramCheck` at `n = 2`, one product at a time: the entries `G_ab` (`a ≤ b`) are the
balanced sums of their four products (`gramEntryModel_two_eq`), the entries of `B G` the sums of
their two products (`gramBGModel_two_eq`), and `gramCheck_two_of` assembles them through the landed
stage lemmas (`gramModels_eq_of_entries`, `gramDefectRows_eq_of_entries`, `gramCheck_eq_of_rows`).
Each product, sum and the final test is a separate kernel run in the generated modules.
Computation-only: no landed definition changes.
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.CertificateSharp CertArith

variable {α : Type} [CertArith α]

/-- The Gram entry `(a, b)` at `n = 2`: the sum of its four products (angle rows, action rows). -/
theorem gramEntryModel_two (K : CertEmbedding α) (W : CertWeight) (cfg : ModelConfig α)
    (pe : PiEnclosure α) (a b : ℕ) :
    gramEntryModel 2 K W cfg pe a b = modelSum W pe
      [CertModel.mul W cfg [3, 0, a, b, 0] (dkAngleModel 2 K W pe 0 a) (dkAngleModel 2 K W pe 0 b),
        CertModel.mul W cfg [3, 0, a, b, 1] (dkAngleModel 2 K W pe 1 a)
          (dkAngleModel 2 K W pe 1 b),
        CertModel.mul W cfg [3, 0, a, b, 2] (dkActionModel 2 K W pe 0 a)
          (dkActionModel 2 K W pe 0 b),
        CertModel.mul W cfg [3, 0, a, b, 3] (dkActionModel 2 K W pe 1 a)
          (dkActionModel 2 K W pe 1 b)] := rfl

theorem gramEntryModel_two_eq [DecidableEq α] {K : CertEmbedding α} {W : CertWeight}
    {cfg : ModelConfig α} {pe : PiEnclosure α} {a b : ℕ} {p₀ p₁ p₂ p₃ E : CertModel α}
    (h₀ : CertModel.mul W cfg [3, 0, a, b, 0] (dkAngleModel 2 K W pe 0 a)
      (dkAngleModel 2 K W pe 0 b) = p₀)
    (h₁ : CertModel.mul W cfg [3, 0, a, b, 1] (dkAngleModel 2 K W pe 1 a)
      (dkAngleModel 2 K W pe 1 b) = p₁)
    (h₂ : CertModel.mul W cfg [3, 0, a, b, 2] (dkActionModel 2 K W pe 0 a)
      (dkActionModel 2 K W pe 0 b) = p₂)
    (h₃ : CertModel.mul W cfg [3, 0, a, b, 3] (dkActionModel 2 K W pe 1 a)
      (dkActionModel 2 K W pe 1 b) = p₃)
    (h : (modelSum W pe [p₀, p₁, p₂, p₃]).segBeq E = true) :
    gramEntryModel 2 K W cfg pe a b = E := by
  rw [gramEntryModel_two, h₀, h₁, h₂, h₃]
  exact CertModel.eq_of_segBeq h

/-- The Gram matrix at `n = 2` from its upper triangle. -/
theorem gramModels_two {K : CertEmbedding α} {W : CertWeight} {cfg : ModelConfig α}
    {pe : PiEnclosure α} {E₀₀ E₀₁ E₁₁ : CertModel α}
    (h₀₀ : gramEntryModel 2 K W cfg pe 0 0 = E₀₀) (h₀₁ : gramEntryModel 2 K W cfg pe 0 1 = E₀₁)
    (h₁₁ : gramEntryModel 2 K W cfg pe 1 1 = E₁₁) :
    gramModels 2 K W cfg pe = [[E₀₀, E₀₁], [E₀₁, E₁₁]] := by
  rw [gramModels_eq_of_entries 2 K W cfg pe
    (E := fun a b => if a = 0 then (if b = 0 then E₀₀ else E₀₁) else E₁₁) ?_]
  · rfl
  · intro a ha b hb hab
    match a, b, ha, hb, hab with
    | 0, 0, _, _, _ => exact h₀₀
    | 0, 1, _, _, _ => exact h₀₁
    | 1, 1, _, _, _ => exact h₁₁
    | 1, 0, _, _, hab => exact absurd hab (by decide)
    | a + 2, _, ha, _, _ => exact absurd ha (by omega)
    | _, b + 2, _, hb, _ => exact absurd hb (by omega)

/-- The entry `(i, j)` of `B G` at `n = 2`: the sum of its two products. -/
theorem gramBGModel_two (B : List (List (CertPoly α))) (G : ModelMatrix α) (W : CertWeight)
    (cfg : ModelConfig α) (pe : PiEnclosure α) (i j : ℕ) :
    gramBGModel 2 B G W cfg pe i j = CertModel.toDeg W pe 0 (modelSum W pe
      [CertModel.mul W cfg [3, 1, i, j, 0] ⟨0, gramInvPoly B i 0, ofInt 0⟩
          (modelMatrixEntry G 0 j),
        CertModel.mul W cfg [3, 1, i, j, 1] ⟨0, gramInvPoly B i 1, ofInt 0⟩
          (modelMatrixEntry G 1 j)]) := rfl

theorem gramBGModel_two_eq [DecidableEq α] {B : List (List (CertPoly α))} {G : ModelMatrix α}
    {W : CertWeight} {cfg : ModelConfig α} {pe : PiEnclosure α} {i j : ℕ} {p₀ p₁ T : CertModel α}
    (h₀ : CertModel.mul W cfg [3, 1, i, j, 0] ⟨0, gramInvPoly B i 0, ofInt 0⟩
      (modelMatrixEntry G 0 j) = p₀)
    (h₁ : CertModel.mul W cfg [3, 1, i, j, 1] ⟨0, gramInvPoly B i 1, ofInt 0⟩
      (modelMatrixEntry G 1 j) = p₁)
    (h : (CertModel.toDeg W pe 0 (modelSum W pe [p₀, p₁])).segBeq T = true) :
    gramBGModel 2 B G W cfg pe i j = T := by
  rw [gramBGModel_two, h₀, h₁]
  exact CertModel.eq_of_segBeq h

/-- The defect row sums at `n = 2` from the entries of `B G`. -/
def gramRowsTwo (W : CertWeight) (T₀₀ T₀₁ T₁₀ T₁₁ : CertModel α) : List α :=
  List.ofFn fun i : Fin 2 => sumUp (fun j : Fin 2 =>
    gramDefectUp W i.val j.val (modelMatrixEntry [[T₀₀, T₀₁], [T₁₀, T₁₁]] i.val j.val))
    (List.finRange 2)

/-- **The Gram check at `n = 2`** from its memoized entries: `G` (upper triangle), `B G`, and the
final bounds test on the row sums. -/
theorem gramCheck_two_of {K : CertEmbedding α} {B : List (List (CertPoly α))} {W : CertWeight}
    {cfg : ModelConfig α} {pe : PiEnclosure α} {σBμ : ℚ} {E₀₀ E₀₁ E₁₁ T₀₀ T₀₁ T₁₀ T₁₁ : CertModel α}
    (h₀₀ : gramEntryModel 2 K W cfg pe 0 0 = E₀₀) (h₀₁ : gramEntryModel 2 K W cfg pe 0 1 = E₀₁)
    (h₁₁ : gramEntryModel 2 K W cfg pe 1 1 = E₁₁)
    (t₀₀ : gramBGModel 2 B [[E₀₀, E₀₁], [E₀₁, E₁₁]] W cfg pe 0 0 = T₀₀)
    (t₀₁ : gramBGModel 2 B [[E₀₀, E₀₁], [E₀₁, E₁₁]] W cfg pe 0 1 = T₀₁)
    (t₁₀ : gramBGModel 2 B [[E₀₀, E₀₁], [E₀₁, E₁₁]] W cfg pe 1 0 = T₁₀)
    (t₁₁ : gramBGModel 2 B [[E₀₀, E₀₁], [E₀₁, E₁₁]] W cfg pe 1 1 = T₁₁)
    (hshape : gramInvShapeOk 2 B = true) {δβ : α × α}
    (h : (if gramBoundsOk (gramRowsTwo W T₀₀ T₀₁ T₁₀ T₁₁) (gramInvRows 2 B W)
          (maxCandidate (gramRowsTwo W T₀₀ T₀₁ T₁₀ T₁₁)) (maxCandidate (gramInvRows 2 B W)) σBμ
        then some (maxCandidate (gramRowsTwo W T₀₀ T₀₁ T₁₀ T₁₁), maxCandidate (gramInvRows 2 B W))
        else none) = some δβ) :
    gramCheck 2 K B W cfg pe σBμ = some δβ := by
  rw [gramCheck_eq_of_rows 2 K B W cfg pe σBμ (dRows := gramRowsTwo W T₀₀ T₀₁ T₁₀ T₁₁) hshape ?_]
  · exact h
  · rw [gramModels_two h₀₀ h₀₁ h₁₁]
    refine gramDefectRows_eq_of_entries 2 B _ W cfg pe
      (T := fun i j => modelMatrixEntry [[T₀₀, T₀₁], [T₁₀, T₁₁]] i j) ?_
    intro i hi j hj
    match i, j, hi, hj with
    | 0, 0, _, _ => exact t₀₀
    | 0, 1, _, _ => exact t₀₁
    | 1, 0, _, _ => exact t₁₀
    | 1, 1, _, _ => exact t₁₁
    | i + 2, _, hi, _ => exact absurd hi (by omega)
    | _, j + 2, _, hj => exact absurd hj (by omega)

end KAM.LG00Cert
