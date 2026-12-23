/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47.Packed
public import K47.EdgeTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Soundness of packed polynomial operations

The word represents the scaled coefficients of d times p in the step
variable t/h. Its value is that polynomial evaluated at the base.
-/
@[expose] public section
noncomputable section
namespace K47.Packed
open Polynomial Coeff

structure Rep (b : ℕ) (h : ℚ) (d : ℕ) (x : Word) (p : Poly) : Prop where
  positive : 0 < d
  eval : p.eval ((2*b)*h) * d = (x.code:ℚ)
  digit : ∀ i : ℕ, ∃ z : ℤ, p.coeff i * h^i * d = (z:ℚ) ∧
    z.natAbs ≤ x.bound ∧ (x.length ≤ i → z = 0)

namespace Rep
variable {b d e : ℕ} {h : ℚ} {x y : Word} {p q : Poly}

theorem constant (b : ℕ) (h : ℚ) (hd : 0 < d) (z : ℤ) :
    Rep b h d (.constant z) (C ((z:ℚ)/d)) := by
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨hd,by rw [eval_C,div_mul_cancel₀ _ hd'];rfl,?_⟩
  rintro (_|i)
  · refine ⟨z,?_,le_rfl,by simp [Word.constant]⟩
    rw [coeff_C_zero,pow_zero,mul_one,div_mul_cancel₀ _ hd']
  · exact ⟨0,by simp, Nat.zero_le _,fun _ ↦ rfl⟩

theorem zero (b : ℕ) (h : ℚ) (hd : 0 < d) : Rep b h d (.constant 0) 0 := by
  simpa only [Int.cast_zero,zero_div,map_zero] using constant b h hd 0

theorem neg (u : Rep b h d x p) : Rep b h d x.neg (-p) := by
  refine ⟨u.positive,?_,?_⟩
  · rw [eval_neg,neg_mul,u.eval]
    simp only [Word.neg,Int.cast_neg]
  intro i
  obtain ⟨z,hz,hb,le⟩ := u.digit i
  refine ⟨-z,?_,by simpa only [Int.natAbs_neg,Word.neg] using hb,fun hi ↦ by rw [le hi,neg_zero]⟩
  rw [coeff_neg,neg_mul,neg_mul,hz,Int.cast_neg]

theorem plus (u : Rep b h d x p) (v : Rep b h d y q) : Rep b h d (x.plus y) (p+q) := by
  refine ⟨u.positive,?_,?_⟩
  · rw [eval_add,add_mul,u.eval,v.eval]
    simp only [Word.plus,Int.cast_add]
  intro i
  obtain ⟨z,hz,hb,le⟩ := u.digit i
  obtain ⟨t,ht,htb,lt⟩ := v.digit i
  refine ⟨z+t,?_,(Int.natAbs_add_le _ _).trans (Nat.add_le_add hb htb),?_⟩
  · rw [coeff_add,add_mul,add_mul,hz,ht,Int.cast_add]
  · intro l
    have eq := max_le_iff.mp (show max x.length y.length ≤ i from l)
    rw [le eq.1,lt eq.2,add_zero]

theorem minus (u : Rep b h d x p) (v : Rep b h d y q) : Rep b h d (x.minus y) (p-q) := by
  rw [sub_eq_add_neg]
  exact u.plus v.neg

theorem scale (u : Rep b h d x p) (z : ℤ) (he : 0 < e) :
    Rep b h (d*e) (x.scale z) (C ((z:ℚ)/e) * p) := by
  have he' : (e:ℚ) ≠ 0 := by exact_mod_cast he.ne'
  refine ⟨Nat.mul_pos u.positive he,?_,?_⟩
  · simp only [Word.scale,eval_mul,eval_C,Nat.cast_mul,Int.cast_mul]
    rw [← u.eval]
    calc
      _ = ((z:ℚ)/e*e)*(p.eval ((2*b)*h) * d) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ he',mul_comm]
  intro i
  obtain ⟨a,ha,hb,le⟩ := u.digit i
  refine ⟨a*z,?_,Int.natAbs_mul _ _ ▸ Nat.mul_le_mul_right z.natAbs hb,
    fun hi ↦ by rw [le hi,zero_mul]⟩
  rw [coeff_C_mul,Nat.cast_mul,Int.cast_mul,← ha]
  calc
    _ = ((z:ℚ)/e*e)*(p.coeff i * h^i * d) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ he',mul_comm]

theorem lift (u : Rep b h d x p) (he : 0 < e) : Rep b h (d*e) (x.scale e) p := by
  have he' : (e:ℚ) ≠ 0 := by exact_mod_cast he.ne'
  simpa only [Int.cast_natCast,div_self he',map_one,one_mul] using u.scale (e:ℤ) he

theorem multInt (u : Rep b h d x p) (z : ℤ) : Rep b h d (x.scale z) (C (z:ℚ) * p) := by
  simpa only [Nat.cast_one,div_one,mul_one] using u.scale z (by decide : 0 < (1:ℕ))

theorem times (u : Rep b h d x p) (v : Rep b h e y q) :
    Rep b h (d*e) (x.times y) (p*q) := by
  refine ⟨Nat.mul_pos u.positive v.positive,?_,?_⟩
  · simp only [Word.times,eval_mul,Nat.cast_mul,Int.cast_mul]
    rw [← u.eval,← v.eval]
    ring
  intro i
  choose a ha ba za using u.digit
  choose c hc bc zc using v.digit
  let f (z : ℕ × ℕ) : ℤ := a z.1 * c z.2
  have zero (l : x.length + y.length ≤ i) :
      ∑ z ∈ Finset.antidiagonal i, f z = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    have eq := Finset.mem_antidiagonal.mp hz
    unfold f
    by_cases h : x.length ≤ z.1
    · rw [za _ h,zero_mul]
    · rw [zc z.2 (by omega),mul_zero]
  refine ⟨∑ z ∈ Finset.antidiagonal i, f z,?_,?_,zero⟩
  · rw [coeff_mul,Finset.sum_mul,Finset.sum_mul,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro z hz
    unfold f
    rw [Int.cast_mul,← ha,← hc,Nat.cast_mul,← Finset.mem_antidiagonal.mp hz,pow_add]
    ring
  · by_cases l : x.length + y.length ≤ i
    · rw [zero l]
      exact Nat.zero_le _
    · apply (Int.natAbs_sum_le _ _).trans
      refine (Finset.sum_le_card_nsmul _ _ (x.bound*y.bound) ?_).trans ?_
      · intro z _
        unfold f
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (ba _) (bc _)
      · rw [Finset.Nat.card_antidiagonal,smul_eq_mul,← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (show i+1 ≤ x.length + y.length by omega))

end Rep
end K47.Packed
end
end
