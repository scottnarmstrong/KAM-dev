/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.Representation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Lower and upper bounds on squared lengths in the packed radial test. -/
public section
noncomputable section
namespace SJSUPacked
open Set

@[expose] def lower (star : Bool) : ℝ := if star then 121/6 else 5
@[expose] def capAt (star : Bool) (a : ℤ) := if star then a.toNat/4 else (3*a.toNat)/2

variable {a p : ℤ} {s : ℝ → ℝ} {star : Bool}

theorem corner (ha : 0 ≤ a) : (a.toNat:ℝ) = (a:ℝ) := by
  exact_mod_cast Int.toNat_of_nonneg ha

theorem cap_real (ha : 0 ≤ a) (star : Bool) :
    (capAt star a : ℝ) ≤ if star then (a:ℝ)/4 else 3*(a:ℝ)/2 := by
  cases star
  · simp only [capAt,Bool.false_eq_true,↓reduceIte]
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),← corner ha]
    exact_mod_cast Nat.div_mul_le_self (3*a.toNat) 2
  · simp only [capAt,↓reduceIte]
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),← corner ha]
    exact_mod_cast Nat.div_mul_le_self a.toNat 4

theorem capped (ha : 0 ≤ a) (hu : a ≤ 1024*2^320) (star : Bool) :
    capAt star a < threshold ∧ a.natAbs ≤ 1024*2^320 := by
  have hn : a.toNat ≤ 1024*2^320 := by
    have hh : (a.toNat:ℤ) ≤ 1024*2^320 := by rwa [Int.toNat_of_nonneg ha]
    exact_mod_cast hh
  have hb : a.natAbs = a.toNat := by omega
  refine ⟨?_,hb.symm ▸ hn⟩
  apply lt_of_le_of_lt (b := 3*(1024*2^320))
  · cases star
    · exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left 3 hn)
    · exact (Nat.div_le_self _ _).trans (hn.trans (Nat.le_mul_of_pos_left _ (by decide)))
  decide +kernel

theorem range_of_test (u : Code s p 148 320 (2^347))
    (h0 : s 0 = (a:ℝ)/2^320) (hl : (if star then 22 else 10 : ℤ)*2^320 < a)
    (hu : a ≤ 1024*2^320) (test : lanes (p-a) 148 (capAt star a) 1 = true)
    {t : ℝ} (ht : |t| ≤ 1/4) : s t ∈ Icc (lower star) 1536 := by
  have hp : (0:ℤ) ≤ (if star then 22 else 10 : ℤ)*2^320 := by
    cases star <;> decide +kernel
  have ha := hp.trans hl.le
  have hc := capped ha hu star
  obtain ⟨xs,he,hn,hs,hf⟩ := u.sub (Code.literal a 320)
  have hh : size xs ≤ threshold :=
    hs.trans ((Nat.add_le_add (le_refl _) hc.2).trans (by decide +kernel))
  have ok := fits_of_size xs hn hh (by decide : 0 < 1)
    (show capAt star a * 1^max 148 0 < threshold by simpa using hc.1)
  have hw := lanesSound hn (by decide) ok (by rw [he]; exact test)
  have id : ∀ r, s r - (a:ℝ)/2^320 = ev xs r / 2^320 :=
    fun r ↦ congrFun hf r
  have hzero : ev xs 0 = 0 := by
    have := id 0
    rw [h0,sub_self,eq_comm,div_eq_zero_iff] at this
    exact this.resolve_right (by positivity)
  have h := zero_geometric hw hzero ht
  have hq : ev xs t = s t * 2^320 - a := by
    have e := (eq_div_iff (by positivity : (2:ℝ)^320 ≠ 0)).mp (id t)
    rw [sub_mul,div_mul_cancel₀ _ (by positivity)] at e
    exact e.symm
  rw [hq,abs_le] at h
  have h₁ : (if star then 22 else 10 : ℝ)*2^320 < a := by
    have cast (n m : ℤ) (h : n*m < a) : (n:ℝ)*(m:ℝ) < a := by exact_mod_cast h
    have hh := cast _ _ hl
    rw [Int.cast_ite,Int.cast_pow,Int.cast_ofNat,Int.cast_ofNat,Int.cast_ofNat] at hh
    exact hh
  have h₂ : (a:ℝ) ≤ 1024*2^320 := by
    have hh : (a:ℝ) ≤ ((1024*2^320:ℤ):ℝ) := Int.cast_le.mpr hu
    rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_ofNat] at hh
    exact hh
  have h₃ := cap_real ha star
  have htpos : (0:ℝ) < 2^320 := by positivity
  generalize heq : (2:ℝ)^320 = r at h h₁ h₂ htpos
  constructor
  · apply le_of_mul_le_mul_right _ htpos
    cases star <;> simp only [lower,Bool.false_eq_true,↓reduceIte] at h₁ h₃ ⊢ <;>
      linarith only [h.1,h₁,h₃]
  apply le_of_mul_le_mul_right _ htpos
  cases star <;> simp only [Bool.false_eq_true,↓reduceIte] at h₁ h₃ <;>
    linarith only [h.2,h₁,h₂,h₃,htpos]

end SJSUPacked
end
