/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.ModelS

/-!
# The Fourier projection onto a sub-box, in closed form (the tails `(1 − Π_S)`)

The order-2 residuals are Fourier tails: `r₁ = (1 − Π_S) P`, `r₂ = (1 − Π_S) G₂`, with `S` the
box `|k_c| ≤ K_c`, `|k_b| ≤ K_b` (minus `0`) inside the layout's box. On a packed value the
projection onto a sub-box is one masked extraction (`maskSel`, `RampM.lean`) with the closed-form
mask `subMask` (a shifted `boxPat`):

* `subSel`, `subSel_iff`: slot `i` is selected iff its row `i / S` and column `i % S` lie in the
  sub-box `[a₀, a₀ + D₀) × [a₁, a₁ + D₁)`;
* `subMask_eq`: the closed form is the packing of the selection;
* `restrictZ`, `SRep_restrict`: the restriction of a packed part is a packed part of the selected
  slots;
* `tfTailOk`, `tfTailOk_spec`: the tail block of one pinned coefficient: the named output is the
  input minus its restriction, and it is pinned.
-/

@[expose] public noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Certificate KAM.Certificate.CertArith KAM.CertificateSharp.Packed

/-- The sub-box selection on a layout of stride `[S, 1]`, from the slot `b = a₀ S + a₁`. -/
def subSel (S b D0 D1 : ℕ) (i : ℕ) : Bool :=
  decide (b ≤ i) && decide (i - b < boxLen S D0 D1) && decide ((i - b) % S < D1)

/-- The sub-box mask in closed form: `v` on the selected slots (one shifted `boxPat`). -/
def subMask (w S b D0 D1 v : ℕ) : ℕ := 2 ^ (w * b) * boxPat w S D0 D1 v

theorem subSel_iff {S a0 a1 D0 D1 i : ℕ} (hS : 0 < S) (hD0 : 1 ≤ D0) (hA : a1 + D1 ≤ S) :
    subSel S (a0 * S + a1) D0 D1 i = true ↔
      a0 ≤ i / S ∧ i / S < a0 + D0 ∧ a1 ≤ i % S ∧ i % S < a1 + D1 := by
  simp only [subSel, boxLen, Bool.and_eq_true, decide_eq_true_iff]
  have hi : S * (i / S) + i % S = i := Nat.div_add_mod i S
  have hm := Nat.mod_lt i hS
  have hD0S : (D0 - 1) * S + S = D0 * S := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hD0]
  constructor
  · rintro ⟨⟨hb, hlt⟩, hmod⟩
    obtain ⟨q, r, hr, he⟩ : ∃ q r, r < S ∧ i - (a0 * S + a1) = q * S + r := by
      refine ⟨(i - (a0 * S + a1)) / S, (i - (a0 * S + a1)) % S, Nat.mod_lt _ hS, ?_⟩
      have := Nat.div_add_mod (i - (a0 * S + a1)) S
      rw [Nat.mul_comm] at this
      omega
    rw [he] at hlt hmod
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hr] at hmod
    have h1 : S * (a0 + q) = a0 * S + q * S := by ring
    have hi' : i = (a1 + r) + S * (a0 + q) := by
      rw [h1]
      omega
    have hr' : a1 + r < S := by omega
    have hdiv : i / S = a0 + q := by
      rw [hi', Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt hr', zero_add]
    have hmod' : i % S = a1 + r := by
      rw [hi', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr']
    rw [hdiv, hmod']
    have hD1 : D1 ≤ S := by omega
    have hlt : q * S + r < (D0 - 1) * S + D1 := of_decide_eq_true hlt
    have hq : q < D0 := by
      have h2 : q * S < D0 * S :=
        calc q * S ≤ q * S + r := Nat.le_add_right _ _
          _ < (D0 - 1) * S + D1 := hlt
          _ ≤ (D0 - 1) * S + S := Nat.add_le_add_left hD1 _
          _ = D0 * S := hD0S
      exact Nat.lt_of_mul_lt_mul_right h2
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨q, hq⟩ : ∃ q, i / S = a0 + q := ⟨i / S - a0, by omega⟩
    obtain ⟨r, hr⟩ : ∃ r, i % S = a1 + r := ⟨i % S - a1, by omega⟩
    have hmul : S * (a0 + q) = a0 * S + q * S := by ring
    rw [hq, hr, hmul] at hi
    have hsub : i - (a0 * S + a1) = q * S + r := by omega
    have hqD : q ≤ D0 - 1 := by omega
    have hqS : q * S ≤ (D0 - 1) * S := Nat.mul_le_mul_right S hqD
    have hrD : r < D1 := by omega
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · rw [hsub]
      apply decide_eq_true
      calc q * S + r < q * S + D1 := Nat.add_lt_add_left hrD _
        _ ≤ (D0 - 1) * S + D1 := Nat.add_le_add_right hqS _
    · rw [hsub, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega : r < S)]
      exact hrD

theorem natF_shift (w b N : ℕ) (g : ℕ → ℕ) :
    2 ^ (w * b) * natF w N g = natF w (b + N) (fun i => if b ≤ i then g (i - b) else 0) := by
  rw [natF_add]
  have h0 : natF w b (fun i => if b ≤ i then g (i - b) else 0) = 0 := by
    rw [natF_congr (h := fun _ => 0) (fun i hi => by simp [show ¬ b ≤ i by omega]),
      natF_zero_fun]
  rw [h0, zero_add]
  congr 1
  exact natF_congr fun i _ => by simp

theorem natF_extend {w N M : ℕ} (hNM : N ≤ M) {g : ℕ → ℕ} (hg : ∀ i, N ≤ i → g i = 0) :
    natF w N g = natF w M g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [natF_add]
  have : natF w k (fun i => g (N + i)) = 0 := by
    rw [natF_congr (h := fun _ => 0) (fun i _ => hg _ (by omega)), natF_zero_fun]
  rw [this, mul_zero, add_zero]

/-- **The sub-box mask** is the packing of the selection. -/
theorem subMask_eq {w S b D0 D1 v N : ℕ} (hw : 0 < w) (hS : 0 < S) (hD : D1 ≤ S) (hD0 : 1 ≤ D0)
    (hN : b + boxLen S D0 D1 ≤ N) :
    subMask w S b D0 D1 v = natF w N (fun i => if subSel S b D0 D1 i then v else 0) := by
  unfold subMask
  rw [← natPack_boxDigits hw hS hD D0 hD0]
  have hbd : natPack w (boxDigits S D1 ((D0 - 1) * S + D1) v) =
      natF w (boxLen S D0 D1) (fun i => if i < boxLen S D0 D1 ∧ i % S < D1 then v else 0) := by
    show natF w (boxLen S D0 D1) (fun i => if i % S < D1 then v else 0) = _
    exact natF_congr fun i hi => by simp [hi]
  rw [hbd, natF_shift, natF_extend hN (fun i hi => by
    have : ¬ (i - b < boxLen S D0 D1) := by omega
    simp [this])]
  refine natF_congr fun i _ => ?_
  simp only [subSel, Bool.and_eq_true, decide_eq_true_iff]
  by_cases hb : b ≤ i <;> simp [hb]

/-- The restriction of a packed part to the sub-box (the selected slots). -/
def restrictZ (w N S b D0 D1 : ℕ) (Z : ℤ) : ℤ :=
  maskSel w N (w - 1) Z (subMask w S b D0 D1 (2 ^ w - 1)) (subMask w S b D0 D1 (2 ^ (w - 1)))

/-- The selected slot data. -/
def restrictSlots (S b D0 D1 : ℕ) (dd : List ℤ) : List ℤ :=
  (List.range dd.length).map fun i => if subSel S b D0 D1 i then dd.getD i 0 else 0

theorem restrictSlots_getD (S b D0 D1 : ℕ) (dd : List ℤ) (i : ℕ) :
    (restrictSlots S b D0 D1 dd).getD i 0 = if subSel S b D0 D1 i then dd.getD i 0 else 0 := by
  unfold restrictSlots
  by_cases hi : i < dd.length
  · simp [List.getD_eq_getElem?_getD, hi]
  · simp [List.getD_eq_getElem?_getD, not_lt.mp hi]

/-- **The restriction of slot data** (layout of stride `[S, 1]`). -/
theorem SRep_restrict {L : PackLayout} {B b D0 D1 : ℕ} {Z : ℤ} {dd : List ℤ} (h : SRep L B Z dd)
    (hw : 0 < L.width) (hB : 2 * B < 2 ^ L.width) (hS : 0 < L.stride.getD 0 0)
    (hD : D1 ≤ L.stride.getD 0 0) (hD0 : 1 ≤ D0)
    (hN : b + boxLen (L.stride.getD 0 0) D0 D1 ≤ L.denseLen) :
    SRep L B (restrictZ L.width L.denseLen (L.stride.getD 0 0) b D0 D1 Z)
      (restrictSlots (L.stride.getD 0 0) b D0 D1 dd) := by
  set S := L.stride.getD 0 0
  have hlen : (restrictSlots S b D0 D1 dd).length = dd.length := by simp [restrictSlots]
  have hbd : ∀ c ∈ dd, |c| < 2 ^ (L.width - 1) := fun c hc => by
    have h1 := h.bound c hc
    have h2 : (2 : ℤ) ^ L.width = 2 * 2 ^ (L.width - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h3 : (2 : ℤ) * B < 2 ^ L.width := by exact_mod_cast hB
    linarith
  have hN' : b + boxLen S D0 D1 ≤ dd.length := by rw [h.len]; exact hN
  refine ⟨by rw [hlen, h.len], ?_, fun c hc => ?_, fun i hi => ?_⟩
  · unfold restrictZ
    rw [← h.pack, ← h.len, subMask_eq hw hS hD hD0 hN', subMask_eq hw hS hD hD0 hN',
      maskSel_eq (w := L.width) (l := L.width - 1) (by omega) hbd (subSel S b D0 D1),
      packSum_eq_sum, hlen]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [restrictSlots_getD]
  · obtain ⟨i, hi, rfl⟩ := mem_getD hc
    rw [restrictSlots_getD]
    split_ifs
    · rw [hlen] at hi
      refine h.bound _ ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi
    · simp
  · rw [restrictSlots_getD] at hi
    split_ifs at hi with hs
    · exact h.box i hi
    · exact absurd rfl hi

/-- The function of the restriction of a packed value (its read-back slots, restricted). -/
def pcFunR (L : PackLayout) (n b D0 D1 : ℕ) (x : PC) (θ : Fin n → ℂ) : ℂ :=
  slotSum L n (restrictSlots (L.stride.getD 0 0) b D0 D1
      (unpackSlots L.width L.denseLen x.re)) θ +
    Complex.I * slotSum L n (restrictSlots (L.stride.getD 0 0) b D0 D1
      (unpackSlots L.width L.denseLen x.im)) θ

/-- The layout facts of the tail block. -/
def tailFactsOk (L : PackLayout) (l b D0 D1 : ℕ) (x : PC) : Bool :=
  boxOk L l x.re && boxOk L l x.im && decide (0 < L.width) && decide (4 * 2 ^ l < 2 ^ L.width) &&
    decide (0 < L.stride.getD 0 0) && decide (D1 ≤ L.stride.getD 0 0) && decide (1 ≤ D0) &&
    decide (b + boxLen (L.stride.getD 0 0) D0 D1 ≤ L.denseLen)

/-- The tail of a packed value: the value minus its restriction to the sub-box. -/
def pcTail (L : PackLayout) (b D0 D1 : ℕ) (x : PC) : PC :=
  ⟨x.re - restrictZ L.width L.denseLen (L.stride.getD 0 0) b D0 D1 x.re,
    x.im - restrictZ L.width L.denseLen (L.stride.getD 0 0) b D0 D1 x.im⟩

/-- **The tail block** of one pinned coefficient: the named output `z` is the input minus its
restriction to the sub-box from the slot `b`, and it is pinned. -/
def tfTailOk (W : CertWeight) (jb : JBook) {α : Type} [CertArith α] (b D0 D1 : ℕ) (x z : PC)
    (nb : α) : Bool :=
  tailFactsOk jb.Lb jb.lb b D0 D1 x && z.re == (pcTail jb.Lb b D0 D1 x).re &&
    z.im == (pcTail jb.Lb b D0 D1 x).im && candPinOk W jb z nb

theorem tfTailOk_spec {W : CertWeight} {jb : JBook} {α : Type} [CertArith α] {b D0 D1 : ℕ}
    {x z : PC} {nb : α} (h : tfTailOk W jb b D0 D1 x z nb = true) :
    tailFactsOk jb.Lb jb.lb b D0 D1 x = true ∧ z = pcTail jb.Lb b D0 D1 x ∧
      candPinOk W jb z nb = true := by
  simp only [tfTailOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, ?_, h4⟩
  cases z
  simp only [pcTail] at h2 h3 ⊢
  rw [h2, h3]

/-- **The tail of a packed value** reads back as the value minus its restriction. -/
theorem pcFun_pcTail {L : PackLayout} {l b D0 D1 n : ℕ} {x : PC}
    (h : tailFactsOk L l b D0 D1 x = true) (θ : Fin n → ℂ) :
    pcFun L n (pcTail L b D0 D1 x) θ = pcFun L n x θ - pcFunR L n b D0 D1 x θ := by
  simp only [tailFactsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hre, him⟩, hw⟩, h4⟩, hS⟩, hD⟩, hD0⟩, hN⟩ := h
  obtain ⟨dr, hr⟩ := boxOk_sound hre
  obtain ⟨di, hi⟩ := boxOk_sound him
  have hl2 : 2 * 2 ^ l < 2 ^ L.width := by omega
  have hl4 : 2 * (2 ^ l + 2 ^ l) < 2 ^ L.width := by omega
  have hrr := SRep_restrict hr hw hl2 hS hD hD0 hN
  have hri := SRep_restrict hi hw hl2 hS hD hD0 hN
  have hsr := SRep.add hr (SRep.neg hrr).1
  have hsi := SRep.add hi (SRep.neg hri).1
  have er : (pcTail L b D0 D1 x).re = x.re + -restrictZ L.width L.denseLen (L.stride.getD 0 0)
      b D0 D1 x.re := by simp [pcTail, sub_eq_add_neg]
  have ei : (pcTail L b D0 D1 x).im = x.im + -restrictZ L.width L.denseLen (L.stride.getD 0 0)
      b D0 D1 x.im := by simp [pcTail, sub_eq_add_neg]
  simp only [pcFun, pcFunR]
  rw [er, ei, SRep_unpack hsr.1 hw hl4, SRep_unpack hsi.1 hw hl4, hsr.2, hsi.2,
    (SRep.neg hrr).2, (SRep.neg hri).2, SRep_unpack hr hw hl2, SRep_unpack hi hw hl2]
  ring

end KAM.CertificateSharp.PackedTF
