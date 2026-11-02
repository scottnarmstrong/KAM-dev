/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.Block

/-!
# The axis ramp, list-walk form (`HD11964-PILOT.md` §7, new layer item 2, the fallback)

The ramp of a packed array along the axis `j` multiplies every slot by the `j`-th entry of its
key: `Σ_k c_k χ_k ↦ Σ_k k_j c_k χ_k` (for a trigonometric polynomial in the angles `λ = 2π θ`
this is `-i ∂_{λ_j}`; only the slot-sum identity `slotSum_rampSlots` is proved here, and a
consumer proves its own link to the derivative). It is what `∂_λ χ` and `ω·∂_λ χ` of a generator candidate need. No single
convolution computes it, so this fallback walks the slots once:

* `unpackSlots` (balanced, `Round.lean`) reads the signed slots;
* `rampAux` multiplies slot `i` by `(keyOf L i)_j`;
* `packBal` packs them back by balanced halving (`packSum` in `O(N log N)` limb work, not the
  quadratic accumulator).

`rampKeyOk` bounds every key entry by `K` once per layout; then `SRep_ramp` and `PCRep.ramp`:
the ramp of a packed array within `B` is a packed array within `K B` of the ramp sum
`Σ_i (keyOf L i)_j d_i χ_{keyOf L i}`.
-/

@[expose] public section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Certificate KAM.CertificateSharp.Packed

/-- Balanced packing (`fuel` halving levels, then `packSum`). -/
def packBal (w : ℕ) : ℕ → List ℤ → ℤ
  | 0, cs => packSum w cs
  | f + 1, cs =>
    if cs.length ≤ 16 then packSum w cs
    else packBal w f (cs.take (cs.length / 2)) +
      2 ^ (w * (cs.length / 2)) * packBal w f (cs.drop (cs.length / 2))

theorem packBal_eq (w : ℕ) : ∀ (f : ℕ) (cs : List ℤ), packBal w f cs = packSum w cs
  | 0, cs => rfl
  | f + 1, cs => by
    rw [packBal]
    split_ifs with h
    · rfl
    · have hk : (cs.take (cs.length / 2)).length = cs.length / 2 :=
        List.length_take_of_le (Nat.div_le_self _ _)
      conv_rhs => rw [← List.take_append_drop (cs.length / 2) cs]
      rw [Certificate.packSum_append, hk, packBal_eq w f, packBal_eq w f]

/-- Slot `i` (from `i₀`) times the `j`-th entry of its key. -/
def rampAux (L : PackLayout) (j : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, c :: cs => ((keyOf L i).getD j 0 * c) :: rampAux L j (i + 1) cs

/-- The ramp of slot data along the axis `j`. -/
def rampSlots (L : PackLayout) (j : ℕ) (d : List ℤ) : List ℤ := rampAux L j 0 d

/-- The ramp of a packed part. -/
def rampZ (L : PackLayout) (j : ℕ) (Z : ℤ) : ℤ :=
  packBal L.width 64 (rampSlots L j (unpackSlots L.width L.denseLen Z))

/-- The ramp of a packed complex array. -/
def pcRamp (L : PackLayout) (j : ℕ) (x : PC) : PC := ⟨rampZ L j x.re, rampZ L j x.im⟩

/-- Every key entry `j` of the layout within `K` (decidable, once per layout). -/
def rampKeyOk (L : PackLayout) (j K : ℕ) : Bool :=
  (List.range L.denseLen).all fun i => decide (|(keyOf L i).getD j 0| ≤ (K : ℤ))

theorem rampAux_length (L : PackLayout) (j : ℕ) :
    ∀ (i : ℕ) (cs : List ℤ), (rampAux L j i cs).length = cs.length
  | _, [] => rfl
  | i, c :: cs => by simp [rampAux, rampAux_length L j (i + 1) cs]

theorem rampAux_getD (L : PackLayout) (j : ℕ) :
    ∀ (i : ℕ) (cs : List ℤ) (m : ℕ),
      (rampAux L j i cs).getD m 0 = (keyOf L (i + m)).getD j 0 * cs.getD m 0
  | _, [], m => by simp [rampAux]
  | i, c :: cs, 0 => by simp [rampAux]
  | i, c :: cs, m + 1 => by
    simp only [rampAux, List.getD_cons_succ]
    rw [rampAux_getD L j (i + 1) cs m]
    congr 3
    omega

theorem rampSlots_getD (L : PackLayout) (j : ℕ) (d : List ℤ) (m : ℕ) :
    (rampSlots L j d).getD m 0 = (keyOf L m).getD j 0 * d.getD m 0 := by
  unfold rampSlots
  rw [rampAux_getD L j 0 d m, Nat.zero_add]

theorem mem_getD {d : List ℤ} {c : ℤ} (h : c ∈ d) : ∃ i < d.length, d.getD i 0 = c := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, hi, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]⟩

/-- **The ramp of slot data.** -/
theorem SRep_ramp {L : PackLayout} {B K j : ℕ} {Z : ℤ}
    {d : List ℤ} (h : SRep L B Z d)
    (hw : 0 < L.width) (hB : 2 * B < 2 ^ L.width) (hK : rampKeyOk L j K = true) :
    SRep L (K * B) (rampZ L j Z) (rampSlots L j d) := by
  simp only [rampKeyOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hK
  have hsb : SlotsBounded L.width d := fun c hc => by
    have := h.bound c hc
    have : (2 : ℤ) * |c| ≤ 2 * B := by linarith
    exact lt_of_le_of_lt this (by exact_mod_cast hB)
  have hun : unpackSlots L.width L.denseLen Z = d := by
    rw [← h.pack, ← h.len]
    exact unpackSlots_packSum hw hsb
  have hlen : (rampSlots L j d).length = d.length := rampAux_length L j 0 d
  refine ⟨by rw [hlen, h.len], ?_, fun c hc => ?_, fun i hi => ?_⟩
  · rw [rampZ, hun, packBal_eq]
  · obtain ⟨i, hi, rfl⟩ := mem_getD hc
    rw [rampSlots_getD, abs_mul]
    have h1 := hK i (by rw [← h.len]; rw [hlen] at hi; exact hi)
    have h2 : |d.getD i 0| ≤ (B : ℤ) := by
      rw [hlen] at hi
      refine h.bound _ ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi
    push_cast
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  · rw [rampSlots_getD] at hi
    exact h.box i (right_ne_zero_of_mul hi)

/-- **The ramp of a packed complex array**: a packed array of the ramp sum. -/
theorem PCRep.ramp {L : PackLayout} {A K j n : ℕ} {x : PC} {F : (Fin n → ℂ) → ℂ}
    (hx : PCRep L A x n F) (hw : 0 < L.width) (hA : 2 * A < 2 ^ L.width)
    (hK : rampKeyOk L j K = true) :
    ∃ dr di : List ℤ, PCRep L (K * A) (pcRamp L j x) n
      (fun θ => slotSum L n (rampSlots L j dr) θ + Complex.I * slotSum L n (rampSlots L j di) θ) ∧
      ∀ θ, F θ = slotSum L n dr θ + Complex.I * slotSum L n di θ := by
  obtain ⟨dr, di, hr, hi, hF⟩ := hx
  exact ⟨dr, di, ⟨_, _, SRep_ramp hr hw hA hK, SRep_ramp hi hw hA hK, fun _ => rfl⟩, hF⟩

/-- The ramp sum, slot by slot: `Σ_i (keyOf L i)_j d_i χ_{keyOf L i}`. -/
theorem slotSum_rampSlots (L : PackLayout) (n j : ℕ) (d : List ℤ) (θ : Fin n → ℂ) :
    slotSum L n (rampSlots L j d) θ = ∑ i ∈ Finset.range d.length,
      (((keyOf L i).getD j 0 * d.getD i 0 : ℤ) : ℂ) * character (certKeyFun n (keyOf L i)) θ := by
  unfold slotSum
  rw [show (rampSlots L j d).length = d.length from rampAux_length L j 0 d]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rampSlots_getD]

end KAM.CertificateSharp.PackedTF
