/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.Ramp

/-!
# The axis ramp in closed form (masked digits)

The list-walk ramp of `Ramp.lean` is OOM-killed at 4 GiB on the HD 11964 worst box (measured,
`HD-LAYER.md`); so is a selection list built slot by slot. Here the ramp along an axis of a
two-axis layout (stride `[S, 1]`) is a closed form in `O(T)` whole-number operations:

`Σ_i (lo_j + c_i) d_i B^i = lo_j Z + Σ_{ℓ < T} 2^ℓ · (Z masked to the slots i with bit ℓ of c_i)`,

with `c_i = i % S` (axis 1) or `c_i = i / S` (axis 0), `B = 2^w`. A masked extraction of the signed
slots is one `&&&` on the offset digits `Y = Z + Σ 2^l B^i`, minus the offset on the selected slots.
The masks are nested `periodic` constants (`bitPat`, `colMask`, `rowMask`): a few powers,
divisions and products, no list.

* `natF`, `natF_add`, `natF_mod`, `periodic_natF`, `bitPat_eq`, `colMask_eq`, `rowMask_eq`: the
  closed forms are the packings of the selections;
* `maskSel_eq`: one masked extraction;
* `rampCol_eq`, `rampRow_eq`: the closed-form ramps equal `packSum` of the ramped slots `rampSlots`;
* `rampZM`, `pcRampM`, `SRep_rampM`, `PCRep.rampM`: on a two-axis layout of stride `[S, 1]`
  (`rampMOk`), the closed-form ramp packs the same slots `rampSlots` as the list walk of
  `Ramp.lean`; the key bound is decided from the box corners (`rampBoundOk`), not slot by slot.
-/

@[expose] public section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Certificate KAM.CertificateSharp.Packed

/-! ### Packings of slot functions -/

/-- `natPack` of the slot function `g` on `N` slots. -/
def natF (w N : ℕ) (g : ℕ → ℕ) : ℕ := natPack w ((List.range N).map g)

theorem natF_add (w a b : ℕ) (g : ℕ → ℕ) :
    natF w (a + b) g = natF w a g + 2 ^ (w * a) * natF w b (fun i => g (a + i)) := by
  unfold natF
  rw [List.range_add, List.map_append, natPack_append, List.length_map, List.length_range,
    List.map_map]
  rfl

theorem natF_congr {w N : ℕ} {g h : ℕ → ℕ} (hgh : ∀ i < N, g i = h i) :
    natF w N g = natF w N h := by
  unfold natF
  congr 1
  exact List.map_congr_left fun i hi => hgh i (List.mem_range.mp hi)

theorem natF_zero_fun (w N : ℕ) : natF w N (fun _ => 0) = 0 := by
  unfold natF
  rw [List.map_const', List.length_range, natPack_replicate_zero]

theorem periodic_eq_natF {w : ℕ} (hw : 0 < w) (N m : ℕ) :
    periodic w N m = natF w N (fun _ => m) := by
  rw [periodic_eq_natPack hw]
  unfold natF
  rw [List.map_const', List.length_range]

theorem natF_lt {w N : ℕ} {g : ℕ → ℕ} (hg : ∀ i < N, g i < 2 ^ w) : natF w N g < 2 ^ (w * N) := by
  unfold natF
  have h := natPack_lt (w := w) (es := (List.range N).map g) (by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    exact hg i (List.mem_range.mp hi))
  simpa using h

/-- Truncation of a packing to its first `N` slots. -/
theorem natF_mod {w N M : ℕ} (hNM : N ≤ M) {g : ℕ → ℕ} (hg : ∀ i < M, g i < 2 ^ w) :
    natF w M g % 2 ^ (w * N) = natF w N g := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [natF_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (natF_lt fun i hi => hg i (by omega))]

/-- `R` copies of a row of `S` slots. -/
theorem periodic_natF {w S : ℕ} (hw : 0 < w) (hS : 0 < S) (h : ℕ → ℕ) :
    ∀ R : ℕ, periodic (w * S) R (natF w S h) = natF w (R * S) (fun i => h (i % S))
  | 0 => by simp [periodic, natF, natPack_nil]
  | R + 1 => by
    rw [periodic_succ (Nat.mul_pos hw hS), periodic_natF hw hS h R,
      show (R + 1) * S = S + R * S by ring, natF_add]
    congr 1
    · exact natF_congr fun i hi => by rw [Nat.mod_eq_of_lt hi]
    · congr 1
      exact natF_congr fun i _ => by rw [Nat.add_mod_left]

/-! ### The masks -/

/-- `K` blocks of `2^ℓ u` empty slots followed by `2^ℓ u` slots holding `v`. -/
def bitPat (w u ℓ K v : ℕ) : ℕ :=
  periodic (w * (2 ^ (ℓ + 1) * u)) K (periodic w (2 ^ ℓ * u) v * 2 ^ (w * (2 ^ ℓ * u)))

/-- The selection `v` at the slots `i` with bit `ℓ` of `i / u` set. -/
def bitSel (u ℓ v : ℕ) (i : ℕ) : ℕ := if (i / u).testBit ℓ then v else 0

theorem bitSel_block {u ℓ v : ℕ} (hu : 0 < u) (q r : ℕ) (hr : r < 2 ^ (ℓ + 1) * u) :
    bitSel u ℓ v (2 ^ (ℓ + 1) * u * q + r) = bitSel u ℓ v r := by
  unfold bitSel
  have h1 : (2 ^ (ℓ + 1) * u * q + r) / u = 2 ^ (ℓ + 1) * q + r / u := by
    rw [show 2 ^ (ℓ + 1) * u * q = u * (2 ^ (ℓ + 1) * q) by ring, Nat.mul_add_div hu]
  have h2 : r / u < 2 ^ (ℓ + 1) := by
    rw [Nat.div_lt_iff_lt_mul hu]
    exact hr
  rw [h1, Nat.testBit_two_pow_mul_add q h2]
  simp only [Nat.lt_add_one, ↓reduceIte]

theorem bitPat_eq {w u : ℕ} (hw : 0 < w) (hu : 0 < u) (ℓ K v : ℕ) :
    bitPat w u ℓ K v = natF w (K * (2 ^ (ℓ + 1) * u)) (bitSel u ℓ v) := by
  have hP : 0 < 2 ^ (ℓ + 1) * u := Nat.mul_pos (Nat.two_pow_pos _) hu
  -- one block
  have hblk : periodic w (2 ^ ℓ * u) v * 2 ^ (w * (2 ^ ℓ * u)) =
      natF w (2 ^ (ℓ + 1) * u) (bitSel u ℓ v) := by
    rw [show 2 ^ (ℓ + 1) * u = 2 ^ ℓ * u + 2 ^ ℓ * u by ring, natF_add]
    have e1 : natF w (2 ^ ℓ * u) (bitSel u ℓ v) = 0 := by
      rw [← natF_zero_fun w (2 ^ ℓ * u)]
      refine natF_congr fun i hi => ?_
      unfold bitSel
      have : i / u < 2 ^ ℓ := by rw [Nat.div_lt_iff_lt_mul hu]; exact hi
      rw [Nat.testBit_lt_two_pow this]
      rfl
    have e2 : natF w (2 ^ ℓ * u) (fun i => bitSel u ℓ v (2 ^ ℓ * u + i)) =
        periodic w (2 ^ ℓ * u) v := by
      rw [periodic_eq_natF hw]
      refine natF_congr fun i hi => ?_
      unfold bitSel
      have h1 : (2 ^ ℓ * u + i) / u = 2 ^ ℓ + i / u := by
        rw [show 2 ^ ℓ * u + i = i + u * 2 ^ ℓ by ring, Nat.add_mul_div_left _ _ hu]
        ring
      have h2 : i / u < 2 ^ ℓ := by rw [Nat.div_lt_iff_lt_mul hu]; exact hi
      rw [h1, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h2]
      rfl
    rw [e1, e2]
    ring
  unfold bitPat
  rw [hblk, periodic_natF hw hP]
  exact natF_congr fun i _ => by
    conv_rhs => rw [← Nat.div_add_mod i (2 ^ (ℓ + 1) * u)]
    rw [bitSel_block hu _ _ (Nat.mod_lt _ hP)]

/-- The column mask (axis 1): `v` at the slots `i < N` with bit `ℓ` of `i % S` set. -/
def colMask (w S N ℓ v : ℕ) : ℕ :=
  periodic (w * S) (N / S + 1) (bitPat w 1 ℓ (S / 2 ^ (ℓ + 1) + 1) v % 2 ^ (w * S)) % 2 ^ (w * N)

/-- The row mask (axis 0): `v` at the slots `i < N` with bit `ℓ` of `i / S` set. -/
def rowMask (w S N ℓ v : ℕ) : ℕ := bitPat w S ℓ (N / (2 ^ (ℓ + 1) * S) + 1) v % 2 ^ (w * N)

theorem bitSel_lt {u ℓ v w : ℕ} (hv : v < 2 ^ w) (i : ℕ) : bitSel u ℓ v i < 2 ^ w := by
  unfold bitSel
  split_ifs
  · exact hv
  · exact Nat.two_pow_pos w

theorem colMask_eq {w S N ℓ v : ℕ} (hw : 0 < w) (hS : 0 < S) (hv : v < 2 ^ w) :
    colMask w S N ℓ v = natF w N (fun i => bitSel 1 ℓ v (i % S)) := by
  unfold colMask
  have hK : S ≤ (S / 2 ^ (ℓ + 1) + 1) * (2 ^ (ℓ + 1) * 1) := by
    have := Nat.lt_div_mul_add (a := S) (Nat.two_pow_pos (ℓ + 1))
    rw [mul_one]
    nlinarith [Nat.div_add_mod S (2 ^ (ℓ + 1)), Nat.mod_lt S (Nat.two_pow_pos (ℓ + 1))]
  rw [bitPat_eq hw Nat.one_pos, natF_mod hK fun i _ => bitSel_lt hv i, periodic_natF hw hS]
  have hR : N ≤ (N / S + 1) * S := by
    nlinarith [Nat.div_add_mod N S, Nat.mod_lt N hS]
  exact natF_mod hR fun i _ => bitSel_lt hv _

theorem rowMask_eq {w S N ℓ v : ℕ} (hw : 0 < w) (hS : 0 < S) (hv : v < 2 ^ w) :
    rowMask w S N ℓ v = natF w N (bitSel S ℓ v) := by
  unfold rowMask
  have hP : 0 < 2 ^ (ℓ + 1) * S := Nat.mul_pos (Nat.two_pow_pos _) hS
  have hK : N ≤ (N / (2 ^ (ℓ + 1) * S) + 1) * (2 ^ (ℓ + 1) * S) := by
    nlinarith [Nat.div_add_mod N (2 ^ (ℓ + 1) * S), Nat.mod_lt N hP]
  rw [bitPat_eq hw hS]
  exact natF_mod hK fun i _ => bitSel_lt hv i

/-! ### Masked extraction of signed slots -/

/-- The slots of `Z` selected by the mask (`2^w - 1` on the selected slots) and the offset (`2^l`
on the same slots), on the offset digits `Z + Σ 2^l B^i`. -/
def maskSel (w N l : ℕ) (Z : ℤ) (mask offs : ℕ) : ℤ :=
  (((Z + (periodic w N (2 ^ l) : ℤ)).toNat &&& mask : ℕ) : ℤ) - (offs : ℤ)

theorem natF_cast (w N : ℕ) (g : ℕ → ℕ) :
    (natF w N g : ℤ) = ∑ i ∈ Finset.range N, (g i : ℤ) * (2 ^ w) ^ i := by
  unfold natF
  rw [natPack_cast, packSum_eq_sum]
  simp only [List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map,
    List.getElem?_range (Finset.mem_range.mp hi)]
  rfl

theorem map_eq_range_map {β : Type*} (d : List ℤ) (f : ℤ → β) :
    d.map f = (List.range d.length).map fun i => f (d.getD i 0) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]

/-- **One masked extraction**: the signed slots of `Z = packSum w d` on the selected slots. -/
theorem maskSel_eq {w l : ℕ} (hlw : l + 1 ≤ w) {d : List ℤ}
    (hd : ∀ c ∈ d, |c| < 2 ^ l) (sel : ℕ → Bool) :
    maskSel w d.length l (packSum w d)
        (natF w d.length fun i => if sel i then 2 ^ w - 1 else 0)
        (natF w d.length fun i => if sel i then 2 ^ l else 0) =
      ∑ i ∈ Finset.range d.length, (if sel i then d.getD i 0 else 0) * (2 ^ w) ^ i := by
  have hw : 0 < w := by omega
  set N := d.length
  have hnn : ∀ c ∈ d, 0 ≤ c + ((2 ^ l : ℕ) : ℤ) := fun c hc => by
    have := hd c hc
    push_cast
    have : -c ≤ |c| := neg_le_abs c
    linarith
  -- the offset digits
  set e : ℕ → ℕ := fun i => (d.getD i 0 + ((2 ^ l : ℕ) : ℤ)).toNat with he
  have hY : (packSum w d + (periodic w N (2 ^ l) : ℤ)).toNat = natF w N e := by
    rw [periodic_cast hw, packSum_add_periodic w (2 ^ l) d hnn, Int.toNat_natCast, map_eq_range_map]
    rfl
  have hgetD : ∀ i < N, 0 ≤ d.getD i 0 + ((2 ^ l : ℕ) : ℤ) := fun i hi => by
    have hm : d.getD i 0 ∈ d := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi
    exact hnn _ hm
  have helt : ∀ i < N, e i < 2 ^ w := fun i hi => by
    have hm : d.getD i 0 ∈ d := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi
    have h1 := hd _ hm
    have h2 : (e i : ℤ) = d.getD i 0 + ((2 ^ l : ℕ) : ℤ) := Int.toNat_of_nonneg (hgetD i hi)
    have h3 : (e i : ℤ) < 2 ^ (l + 1) := by
      rw [h2, pow_succ]
      push_cast
      have : d.getD i 0 ≤ |d.getD i 0| := le_abs_self _
      linarith
    have h4 : (2 : ℤ) ^ (l + 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hlw
    exact_mod_cast h3.trans_le h4
  -- the mask picks the offset digits on the selection
  have hland : natF w N e &&& natF w N (fun i => if sel i then 2 ^ w - 1 else 0) =
      natF w N (fun i => if sel i then e i else 0) := by
    unfold natF
    rw [natPack_land (by simp) (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        exact helt i (List.mem_range.mp hi))
      (fun x hx => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
        split_ifs
        · exact Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
        · exact Nat.two_pow_pos w)]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
    have hi : i < N := by simpa using h2
    split_ifs
    · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (helt i hi)]
    · exact Nat.and_zero _
  unfold maskSel
  rw [hY, hland, natF_cast, natF_cast, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  split_ifs
  · rw [← sub_mul]
    congr 1
    rw [Int.toNat_of_nonneg (hgetD i hi')]
    push_cast
    ring
  · simp

/-! ### The closed-form ramps -/

/-- `Σ_{ℓ < T} 2^ℓ [bit ℓ of c]`. -/
theorem sum_testBit {T c : ℕ} (hc : c < 2 ^ T) :
    ∑ ℓ ∈ Finset.range T, (2 : ℤ) ^ ℓ * (if c.testBit ℓ then 1 else 0) = c := by
  induction T generalizing c with
  | zero => simp at hc; simp [hc]
  | succ T ih =>
    rw [Finset.sum_range_succ']
    have h2 : c / 2 < 2 ^ T := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      rw [pow_succ] at hc
      exact hc
    have hsh : ∀ ℓ ∈ Finset.range T, (2 : ℤ) ^ (ℓ + 1) * (if c.testBit (ℓ + 1) then 1 else 0) =
        2 * ((2 : ℤ) ^ ℓ * (if (c / 2).testBit ℓ then 1 else 0)) := fun ℓ _ => by
      rw [Nat.testBit_succ, pow_succ]
      ring
    rw [Finset.sum_congr rfl hsh, ← Finset.mul_sum, ih h2, pow_zero, one_mul, Nat.testBit_zero]
    have := Nat.div_add_mod c 2
    rcases Nat.mod_two_eq_zero_or_one c with h | h
    · simp [h]
      omega
    · simp [h]
      omega

/-- The ramp along the columns (axis 1): `lo Z + Σ_ℓ 2^ℓ (Z masked to bit ℓ of i % S)`. -/
def rampCol (w S N l T : ℕ) (lo : ℤ) (Z : ℤ) : ℤ :=
  lo * Z + ((List.range T).map fun ℓ =>
    2 ^ ℓ * maskSel w N l Z (colMask w S N ℓ (2 ^ w - 1)) (colMask w S N ℓ (2 ^ l))).sum

/-- The ramp along the rows (axis 0): `lo Z + Σ_ℓ 2^ℓ (Z masked to bit ℓ of i / S)`. -/
def rampRow (w S N l T : ℕ) (lo : ℤ) (Z : ℤ) : ℤ :=
  lo * Z + ((List.range T).map fun ℓ =>
    2 ^ ℓ * maskSel w N l Z (rowMask w S N ℓ (2 ^ w - 1)) (rowMask w S N ℓ (2 ^ l))).sum

theorem bitSel_ite (u ℓ v i : ℕ) :
    bitSel u ℓ v i = if (i / u).testBit ℓ then v else 0 := rfl

/-- The general masked ramp: `lo Z + Σ_ℓ 2^ℓ (masked)` for any slot offsets `c i < 2^T`. -/
theorem ramp_sum {w l T : ℕ} (hlw : l + 1 ≤ w) {d : List ℤ} (hd : ∀ c ∈ d, |c| < 2 ^ l)
    (c : ℕ → ℕ) (hc : ∀ i < d.length, c i < 2 ^ T) (lo : ℤ) :
    lo * packSum w d + ((List.range T).map fun ℓ =>
      2 ^ ℓ * maskSel w d.length l (packSum w d)
        (natF w d.length fun i => if (c i).testBit ℓ then 2 ^ w - 1 else 0)
        (natF w d.length fun i => if (c i).testBit ℓ then 2 ^ l else 0)).sum =
      ∑ i ∈ Finset.range d.length, (lo + c i) * d.getD i 0 * (2 ^ w) ^ i := by
  rw [list_sum_map_range_eq]
  simp only [maskSel_eq hlw hd]
  rw [packSum_eq_sum, Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hb := sum_testBit (hc i (Finset.mem_range.mp hi))
  have : ∑ ℓ ∈ Finset.range T, (2 : ℤ) ^ ℓ *
      ((if (c i).testBit ℓ then d.getD i 0 else 0) * (2 ^ w) ^ i) =
      (∑ ℓ ∈ Finset.range T, (2 : ℤ) ^ ℓ * (if (c i).testBit ℓ then 1 else 0)) *
        (d.getD i 0 * (2 ^ w) ^ i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    split_ifs <;> ring
  rw [this, hb]
  ring

/-- **The column ramp** equals the slot sum `Σ (lo + i % S) d_i B^i`. -/
theorem rampCol_eq {w S l T : ℕ} (hS : 0 < S) (hlw : l + 1 ≤ w) {d : List ℤ}
    (hd : ∀ c ∈ d, |c| < 2 ^ l) (hT : S ≤ 2 ^ T) (lo : ℤ) :
    rampCol w S d.length l T lo (packSum w d) =
      ∑ i ∈ Finset.range d.length, (lo + (i % S : ℕ)) * d.getD i 0 * (2 ^ w) ^ i := by
  have hw : 0 < w := by omega
  have h1 : (2 : ℕ) ^ w - 1 < 2 ^ w := Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
  have h2 : (2 : ℕ) ^ l < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  unfold rampCol
  simp only [colMask_eq hw hS h1, colMask_eq hw hS h2, bitSel_ite, Nat.div_one]
  exact ramp_sum hlw hd (fun i => i % S) (fun i _ => (Nat.mod_lt i hS).trans_le hT) lo

/-- **The row ramp** equals the slot sum `Σ (lo + i / S) d_i B^i`. -/
theorem rampRow_eq {w S l T : ℕ} (hS : 0 < S) (hlw : l + 1 ≤ w) {d : List ℤ}
    (hd : ∀ c ∈ d, |c| < 2 ^ l) (hT : ∀ i < d.length, i / S < 2 ^ T) (lo : ℤ) :
    rampRow w S d.length l T lo (packSum w d) =
      ∑ i ∈ Finset.range d.length, (lo + (i / S : ℕ)) * d.getD i 0 * (2 ^ w) ^ i := by
  have hw : 0 < w := by omega
  have h1 : (2 : ℕ) ^ w - 1 < 2 ^ w := Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos
  have h2 : (2 : ℕ) ^ l < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  unfold rampRow
  simp only [rowMask_eq hw hS h1, rowMask_eq hw hS h2]
  exact ramp_sum hlw hd (fun i => i / S) hT lo

/-! ### On a two-axis layout -/

/-- The layout has two axes, stride `[S, 1]` with `0 < S ≤ 2^T` and `denseLen ≤ S 2^T` (so the
row and column offsets have `T` bits); decided once per layout. -/
def rampMOk (L : PackLayout) (T : ℕ) : Bool :=
  L.dims.length == 2 && L.stride == [L.stride.getD 0 0, 1] && decide (0 < L.stride.getD 0 0) &&
    decide (L.stride.getD 0 0 ≤ 2 ^ T) && decide (L.denseLen ≤ L.stride.getD 0 0 * 2 ^ T)

/-- Every key entry `j` of a box slot within `K`: `-K ≤ lo_j` and `lo_j + dims_j - 1 ≤ K` (two
comparisons, no walk over the slots). -/
def rampBoundOk (L : PackLayout) (j K : ℕ) : Bool :=
  decide (-(K : ℤ) ≤ L.lo.getD j 0) && decide (L.lo.getD j 0 + L.dims.getD j 0 - 1 ≤ K)

/-- **The closed-form ramp** of a packed part along the axis `j` (`0`: rows, otherwise columns). -/
def rampZM (L : PackLayout) (j T : ℕ) (Z : ℤ) : ℤ :=
  if j = 0 then rampRow L.width (L.stride.getD 0 0) L.denseLen (L.width - 1) T (L.lo.getD 0 0) Z
  else rampCol L.width (L.stride.getD 0 0) L.denseLen (L.width - 1) T (L.lo.getD 1 0) Z

/-- The closed-form ramp of a packed complex array. -/
def pcRampM (L : PackLayout) (j T : ℕ) (x : PC) : PC := ⟨rampZM L j T x.re, rampZM L j T x.im⟩

theorem rampMOk_spec {L : PackLayout} {T : ℕ} (h : rampMOk L T = true) :
    L.dims.length = 2 ∧ L.stride = [L.stride.getD 0 0, 1] ∧ 0 < L.stride.getD 0 0 ∧
      L.stride.getD 0 0 ≤ 2 ^ T ∧ L.denseLen ≤ L.stride.getD 0 0 * 2 ^ T := by
  simp only [rampMOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- The key of slot `i` on a two-axis layout of stride `[S, 1]`: row `i / S`, column `i % S`. -/
theorem keyOf_getD_two {L : PackLayout} {S : ℕ} (hd : L.dims.length = 2)
    (hs : L.stride = [S, 1]) (i : ℕ) :
    (keyOf L i).getD 0 0 = L.lo.getD 0 0 + ((i / S : ℕ) : ℤ) ∧
      (keyOf L i).getD 1 0 = L.lo.getD 1 0 + ((i % S : ℕ) : ℤ) := by
  unfold keyOf
  rw [hd, hs]
  simp [packDigits, List.getD_eq_getElem?_getD]

/-- The key bound of a box slot from `rampBoundOk`. -/
theorem keyOf_bound {L : PackLayout} {j K i : ℕ} (hwf : layoutWf L = true)
    (hj : j < L.dims.length) (hK : rampBoundOk L j K = true) (hi : InBox L i) :
    |(keyOf L i).getD j 0| ≤ (K : ℤ) := by
  simp only [rampBoundOk, Bool.and_eq_true, decide_eq_true_eq] at hK
  obtain ⟨u, hu, hlt, rfl⟩ := hi
  rw [keyOf_packDot hwf hu hlt]
  have hget : ((List.range L.dims.length).map fun j => L.lo.getD j 0 + (u.getD j 0 : ℤ)).getD j 0 =
      L.lo.getD j 0 + (u.getD j 0 : ℤ) := by
    simp [List.getD_eq_getElem?_getD, hj]
  rw [hget, abs_le]
  have h1 := hlt j hj
  have h2 : ((u.getD j 0 : ℕ) : ℤ) + 1 ≤ (L.dims.getD j 0 : ℤ) := by exact_mod_cast h1
  constructor <;> omega

/-- **The closed-form ramp of slot data** (two-axis layout): the same slots as the list walk. -/
theorem SRep_rampM {L : PackLayout} {B K j T : ℕ} {Z : ℤ} {d : List ℤ} (h : SRep L B Z d)
    (hw : 0 < L.width) (hB : 2 * B < 2 ^ L.width) (hj : j < 2) (hwf : layoutWf L = true)
    (hM : rampMOk L T = true) (hK : rampBoundOk L j K = true) :
    SRep L (K * B) (rampZM L j T Z) (rampSlots L j d) := by
  obtain ⟨hd2, hs, hS, hST, hNT⟩ := rampMOk_spec hM
  set S := L.stride.getD 0 0
  have hlen : (rampSlots L j d).length = d.length := rampAux_length L j 0 d
  have hdl : d.length = L.denseLen := h.len
  have hbd : ∀ c ∈ d, |c| < 2 ^ (L.width - 1) := fun c hc => by
    have h1 := h.bound c hc
    have h2 : (2 : ℤ) ^ L.width = 2 * 2 ^ (L.width - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h3 : (2 : ℤ) * B < 2 ^ L.width := by exact_mod_cast hB
    linarith
  have hlw : L.width - 1 + 1 ≤ L.width := by omega
  refine ⟨by rw [hlen, hdl], ?_, fun c hc => ?_, fun i hi => ?_⟩
  · rw [packSum_eq_sum, hlen, ← h.pack]
    unfold rampZM
    split_ifs with hj0
    · subst hj0
      rw [← hdl, rampRow_eq hS hlw hbd (fun i hi => by
        rw [Nat.div_lt_iff_lt_mul hS, mul_comm]
        omega)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [rampSlots_getD, (keyOf_getD_two hd2 hs i).1]
    · have hj1 : j = 1 := by omega
      subst hj1
      rw [← hdl, rampCol_eq hS hlw hbd hST]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [rampSlots_getD, (keyOf_getD_two hd2 hs i).2]
  · obtain ⟨i, hi, rfl⟩ := mem_getD hc
    rw [rampSlots_getD, abs_mul]
    by_cases hz : d.getD i 0 = 0
    · rw [hz, abs_zero, mul_zero]
      positivity
    · have h1 := keyOf_bound hwf (by omega) hK (h.box i hz)
      have h2 : |d.getD i 0| ≤ (B : ℤ) := by
        rw [hlen] at hi
        refine h.bound _ ?_
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        exact List.getElem_mem hi
      push_cast
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  · rw [rampSlots_getD] at hi
    exact h.box i (right_ne_zero_of_mul hi)

/-- **The closed-form ramp of a packed complex array**: a packed array of the ramp sum (as
`PCRep.ramp`, without the list walk). -/
theorem PCRep.rampM {L : PackLayout} {A K j T n : ℕ} {x : PC} {F : (Fin n → ℂ) → ℂ}
    (hx : PCRep L A x n F) (hw : 0 < L.width) (hA : 2 * A < 2 ^ L.width) (hj : j < 2)
    (hwf : layoutWf L = true) (hM : rampMOk L T = true) (hK : rampBoundOk L j K = true) :
    ∃ dr di : List ℤ, PCRep L (K * A) (pcRampM L j T x) n
      (fun θ => slotSum L n (rampSlots L j dr) θ + Complex.I * slotSum L n (rampSlots L j di) θ) ∧
      ∀ θ, F θ = slotSum L n dr θ + Complex.I * slotSum L n di θ := by
  obtain ⟨dr, di, hr, hi, hF⟩ := hx
  exact ⟨dr, di, ⟨_, _, SRep_rampM hr hw hA hj hwf hM hK, SRep_rampM hi hw hA hj hwf hM hK,
    fun _ => rfl⟩, hF⟩

end KAM.CertificateSharp.PackedTF
