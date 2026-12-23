/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47.PackedRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reading a packed residual without carries
-/
@[expose] public section
noncomputable section
namespace K47.Packed
open Polynomial Coeff

def encode (b n : ℕ) (f : ℕ → ℤ) := ∑ i ∈ Finset.range n, f i * (2*(b:ℤ))^i

theorem digits {b : ℕ} {u : ℤ} (v : ℤ) (le : u.natAbs < b) :
    low b (u + v*(2*b)) = u ∧ high b (u + v*(2*b)) = v := by
  have pos : 0 ≤ u + b := by omega
  have lt : u + b < 2*(b:ℤ) := by omega
  have ne : 2*(b:ℤ) ≠ 0 := by omega
  unfold low high
  rw [add_right_comm,Int.add_mul_emod_self_right,Int.emod_eq_of_lt pos lt,
    Int.add_mul_ediv_right _ _ ne,Int.ediv_eq_zero_of_lt pos lt]
  simp

theorem encode_succ (b n : ℕ) (f : ℕ → ℤ) :
    encode b (n+1) f = f 0 + encode b n (fun i ↦ f (i+1))*(2*b) := by
  unfold encode
  rw [Finset.sum_range_succ',Finset.sum_mul,pow_zero,mul_one,add_comm]
  simp only [pow_succ,mul_assoc]

theorem mass_exact {b : ℕ} (f : ℕ → ℤ) (test : ∀ i, (f i).natAbs < b) (n : ℕ) :
    mass b n (encode b n f) = ∑ i ∈ Finset.range n, (f i).natAbs := by
  induction n generalizing f with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass,encode_succ,(digits _ (test 0)).1,(digits _ (test 0)).2,
      ih _ (fun i ↦ test (i+1)),Finset.sum_range_succ',add_comm]

variable {b n d : ℕ} {f : ℕ → ℤ} {p : Poly} {h : ℚ} {x : Word}

theorem size_range (sub : p.support ⊆ Finset.range n) :
    size h p = ∑ i ∈ Finset.range n, |p.coeff i| * h^i := by
  apply Finset.sum_subset sub
  intro i _ ne
  simp only [mem_support_iff,not_not] at ne
  rw [ne,abs_zero,zero_mul]

theorem split_size (p : Poly) (h : ℚ) :
    size h p = |p.eval 0| + size h (p-C (p.eval 0)) := by
  let q := p-C (p.eval 0)
  let m := max p.natDegree q.natDegree
  have sub (a : Poly) (le : a.natDegree ≤ m) : a.support ⊆ Finset.range (m+1) :=
    fun _ hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_ne_zero
      (mem_support_iff.mp hi)).trans le))
  rw [size_range (sub p (le_max_left _ _)),size_range (sub q (le_max_right _ _)),
    Finset.sum_range_succ',Finset.sum_range_succ']
  simp [q,coeff_sub,coeff_zero_eq_eval_zero,add_comm]

namespace Rep
variable (r : Rep b h d x p)
include r

theorem support (hh : 0 < h) : p.support ⊆ Finset.range x.length := by
  intro i hi
  by_contra outside
  obtain ⟨z,eq,_,tail⟩ := r.digit i
  rw [tail (le_of_not_gt (fun lt ↦ outside (Finset.mem_range.mpr lt))),Int.cast_zero] at eq
  have dz : (d:ℚ) ≠ 0 := by exact_mod_cast r.positive.ne'
  exact (mem_support_iff.mp hi) ((mul_eq_zero.mp
    ((mul_eq_zero.mp eq).resolve_right dz)).resolve_right (pow_ne_zero _ hh.ne'))

theorem code (hh : 0 < h) {f : ℕ → ℤ} (eq : ∀ i, p.coeff i * h^i * d = (f i:ℚ)) :
    x.code = encode b x.length f := by
  apply (Int.cast_inj (α := ℚ)).mp
  rw [← r.eval,eval_eq_sum,Polynomial.sum_def,encode,Int.cast_sum]
  have sub := r.support hh
  rw [Finset.sum_subset sub (fun i _ ne ↦ by
    have q : p.coeff i = 0 := by simpa [mem_support_iff] using ne
    rw [q,zero_mul]),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul,← eq,Int.cast_pow,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,mul_pow]
  ring

theorem output (hh : 0 < h) (safe : x.bound < b) :
    (x.size b:ℚ) = size h p * d ∧ (low b x.code : ℚ) = p.eval 0*d := by
  choose f hf bound tail using r.digit
  have eq := r.code hh hf
  have test (i : ℕ) := (bound i).trans_lt safe
  constructor
  · rw [Word.size,eq,mass_exact f test,size_range (r.support hh),Nat.cast_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_natAbs,Int.cast_abs,← hf,abs_mul,abs_mul,abs_pow,abs_of_pos hh,
      abs_of_nonneg (Nat.cast_nonneg d : (0:ℚ) ≤ d)]
  · have first : low b (encode b x.length f) = f 0 := by
      cases hn : x.length with
      | zero =>
        have hz := tail 0 hn.le
        rw [show encode b 0 f = f 0 + 0*(2*b) by simp [encode,hz]]
        exact (digits _ (test 0)).1
      | succ n =>
        rw [encode_succ]
        exact (digits _ (test 0)).1
    rw [eq,first,← hf,pow_zero,mul_one,coeff_zero_eq_eval_zero]

theorem lower_eq (hh : 0 < h) (safe : x.bound < b) :
    (x.lower b:ℚ) = lower h p * d := by
  obtain ⟨a,c⟩ := r.output hh safe
  simp only [Word.lower,Int.cast_sub,Int.cast_add,Int.natCast_natAbs,Int.cast_abs,
    Int.cast_natCast,c,a,abs_mul,abs_of_nonneg (Nat.cast_nonneg d : (0:ℚ) ≤ d),lower]
  rw [split_size]
  ring

end Rep
end K47.Packed
end
end
