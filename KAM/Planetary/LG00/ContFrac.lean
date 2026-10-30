/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Continued fractions of surds `(P + Q√5)/R` ending in a golden tail

A *chain* `CFChain ξ as η` says that the continued-fraction algorithm of Mathlib's
`Real.convergent` (`⌊ξ⌋`, then `(fract ξ)⁻¹`) produces the partial quotients `as` from `ξ` and
reaches the complete quotient `η`. Then

* `convergent_length_add`: `ξ.convergent (|as| + m) = cfEval as (η.convergent m)`;
* `convergent_mem_convList`: for `n < |as|`, `ξ.convergent n` lies in the explicit list
  `convList as` of the first `|as|` convergents.

`chainOk` is a computable test of a chain of surds `(P + Q√5)/R` (each step is the `ℤ[√5]`
identity `ξ = a + 1/ξ'` together with `ξ' > 1` from a rational enclosure of `√5`), with soundness
`chainOk_sound`. The golden ratio is its own complete quotient, so
`φ.convergent m = F(m+2)/F(m+1)` (`convergent_goldenRatio`), and `cfEval_eq_mob` writes
`cfEval as` as the Moebius map `mob as` of nonnegative quotients.
-/

@[expose] public section

namespace KAM.Planetary.LG00.CF

open Real
open scoped goldenRatio

/-! ### Chains and convergents -/

/-- `CFChain ξ as η`: the continued-fraction algorithm takes `ξ` through the partial quotients
`as` to the complete quotient `η`. -/
def CFChain : ℝ → List ℤ → ℝ → Prop
  | ξ, [], η => ξ = η
  | ξ, a :: as, η => ⌊ξ⌋ = a ∧ CFChain (Int.fract ξ)⁻¹ as η

/-- The finite continued fraction `a₀ + 1/(a₁ + ⋯ + 1/(a_{k-1} + 1/x))`. -/
def cfEval : List ℤ → ℚ → ℚ
  | [], x => x
  | a :: as, x => a + (cfEval as x)⁻¹

/-- The list of the convergents `[a₀; a₁, …, a_j]`, `j < |as|`. -/
def convList : List ℤ → List ℚ
  | [] => []
  | a :: as => (a : ℚ) :: (convList as).map fun c => a + c⁻¹

theorem convergent_length_add {ξ η : ℝ} {as : List ℤ} (h : CFChain ξ as η) (m : ℕ) :
    ξ.convergent (as.length + m) = cfEval as (η.convergent m) := by
  induction as generalizing ξ with
  | nil =>
    have h' : ξ = η := h
    subst h'
    simp [cfEval]
  | cons a as ih =>
    obtain ⟨h1, h2⟩ := h
    rw [List.length_cons, show as.length + 1 + m = (as.length + m) + 1 by omega,
      Real.convergent_succ, ih h2, h1]
    rfl

theorem convergent_mem_convList {ξ η : ℝ} {as : List ℤ} (h : CFChain ξ as η) {n : ℕ}
    (hn : n < as.length) : ξ.convergent n ∈ convList as := by
  induction as generalizing ξ n with
  | nil => simp at hn
  | cons a as ih =>
    obtain ⟨h1, h2⟩ := h
    cases n with
    | zero => simp [convList, h1]
    | succ n =>
      rw [Real.convergent_succ, h1, convList]
      exact List.mem_cons_of_mem _
        (List.mem_map_of_mem (f := fun c : ℚ => (a : ℚ) + c⁻¹)
          (ih h2 (by simpa using hn)))

/-! ### `√5` and the golden tail -/

theorem sq_sqrt5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem one_lt_sqrt5 : 1 < √5 := by
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem floor_goldenRatio : ⌊φ⌋ = 1 := by
  rw [Int.floor_eq_iff]
  constructor
  · norm_num [one_lt_goldenRatio.le]
  · norm_num [goldenRatio_lt_two]

theorem inv_fract_goldenRatio : (Int.fract φ)⁻¹ = φ := by
  have h : φ - 1 = φ⁻¹ := by
    rw [inv_goldenRatio]
    linarith [goldenRatio_add_goldenConj]
  rw [Int.fract, floor_goldenRatio]
  push_cast
  rw [h, inv_inv]

theorem convergent_goldenRatio (m : ℕ) :
    Real.convergent φ m = (Nat.fib (m + 2) : ℚ) / Nat.fib (m + 1) := by
  induction m with
  | zero => simp [floor_goldenRatio]
  | succ m ih =>
    rw [Real.convergent_succ, inv_fract_goldenRatio, ih, floor_goldenRatio, inv_div]
    have h1 : (0 : ℚ) < Nat.fib (m + 2) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    rw [show m + 1 + 2 = (m + 1) + 2 by rfl, Nat.fib_add_two (n := m + 1)]
    push_cast
    field_simp
    ring

/-! ### One step of the algorithm on a surd `(P + Q√5)/R` -/

/-- The surd `(P + Q√5)/R` of a triple `(P, Q, R)`. -/
noncomputable def surd (c : ℤ × ℤ × ℤ) : ℝ := (c.1 + c.2.1 * √5) / c.2.2

/-- The rational test of one step `(P + Q√5)/R = a + R'/(P' + Q'√5)` with
`(P' + Q'√5)/R' > 1`, for `√5 ∈ [slo, shi]`. -/
def stepOk (slo shi : ℚ) (P Q R a P' Q' R' : ℤ) : Bool :=
  decide (0 < R) && decide (0 < R') && ((P - a * R) * P' + 5 * Q * Q' == R * R') &&
    ((P - a * R) * Q' + Q * P' == 0) &&
    decide ((R' : ℚ) < P' + Q' * (if 0 ≤ Q' then slo else shi))

theorem surd_step {slo shi : ℚ} (hlo : (slo : ℝ) ≤ √5) (hhi : √5 ≤ shi)
    {P Q R a P' Q' R' : ℤ} (h : stepOk slo shi P Q R a P' Q' R' = true) :
    ⌊surd (P, Q, R)⌋ = a ∧ (Int.fract (surd (P, Q, R)))⁻¹ = surd (P', Q', R') := by
  simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hR, hR'⟩, h1⟩, h2⟩, h3⟩ := h
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hR0' : (0 : ℝ) < R' := by exact_mod_cast hR'
  have hpos : (R' : ℝ) < P' + Q' * √5 := by
    split_ifs at h3 with hQ
    · have h3' : ((R' : ℚ) : ℝ) < ((P' + Q' * slo : ℚ) : ℝ) := by exact_mod_cast h3
      have hQ' : (0 : ℝ) ≤ Q' := by exact_mod_cast hQ
      push_cast at h3'
      nlinarith
    · have h3' : ((R' : ℚ) : ℝ) < ((P' + Q' * shi : ℚ) : ℝ) := by exact_mod_cast h3
      have hQ' : (Q' : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hQ).le
      push_cast at h3'
      nlinarith
  have h5 := sq_sqrt5
  have h1' : ((P : ℝ) - a * R) * P' + 5 * Q * Q' = R * R' := by exact_mod_cast h1
  have h2' : ((P : ℝ) - a * R) * Q' + Q * P' = 0 := by exact_mod_cast h2
  have hid : ((P : ℝ) - a * R + Q * √5) * (P' + Q' * √5) = R * R' := by
    linear_combination h1' + √5 * h2' + (Q : ℝ) * Q' * h5
  set η := surd (P', Q', R') with hη_def
  have hη : 1 < η := by
    simp only [hη_def, surd]
    rw [lt_div_iff₀ hR0']
    linarith
  have hS : (0 : ℝ) < P' + Q' * √5 := by linarith
  have key : surd (P, Q, R) = a + η⁻¹ := by
    simp only [hη_def, surd, inv_div]
    rw [div_eq_iff hR0.ne', add_mul, div_mul_eq_mul_div, ← sub_eq_iff_eq_add',
      eq_div_iff hS.ne']
    linear_combination hid
  have hi0 : 0 < η⁻¹ := inv_pos.mpr (by linarith)
  have hi1 : η⁻¹ < 1 := inv_lt_one_of_one_lt₀ hη
  have hfl : ⌊surd (P, Q, R)⌋ = a := by
    rw [Int.floor_eq_iff, key]
    constructor <;> linarith
  refine ⟨hfl, ?_⟩
  rw [Int.fract, hfl, key, add_sub_cancel_left, inv_inv]

/-! ### Chains of surds -/

/-- The rational test of a chain: each entry `(a, P', Q', R')` is one step from the current
surd to `(P' + Q'√5)/R'` with partial quotient `a`. -/
def chainOk (slo shi : ℚ) : ℤ × ℤ × ℤ → List (ℤ × ℤ × ℤ × ℤ) → Bool
  | _, [] => true
  | (P, Q, R), (a, P', Q', R') :: rest =>
    stepOk slo shi P Q R a P' Q' R' && chainOk slo shi (P', Q', R') rest

/-- The last surd of a chain. -/
def chainEnd : ℤ × ℤ × ℤ → List (ℤ × ℤ × ℤ × ℤ) → ℤ × ℤ × ℤ
  | c, [] => c
  | _, (_, P', Q', R') :: rest => chainEnd (P', Q', R') rest

theorem chainOk_sound {slo shi : ℚ} (hlo : (slo : ℝ) ≤ √5) (hhi : √5 ≤ shi) :
    ∀ (c : ℤ × ℤ × ℤ) (steps : List (ℤ × ℤ × ℤ × ℤ)), chainOk slo shi c steps = true →
      CFChain (surd c) (steps.map Prod.fst) (surd (chainEnd c steps))
  | c, [], _ => by simp [CFChain, chainEnd]
  | (P, Q, R), (a, P', Q', R') :: rest, h => by
    simp only [chainOk, Bool.and_eq_true] at h
    obtain ⟨hs, hr⟩ := h
    obtain ⟨hf, hi⟩ := surd_step hlo hhi hs
    refine ⟨hf, ?_⟩
    rw [hi]
    exact chainOk_sound hlo hhi (P', Q', R') rest hr

/-! ### Moebius form of a finite continued fraction -/

/-- The coefficients of a Moebius map `x ↦ (p1 x + p0)/(q1 x + q0)`. -/
structure Mob where
  /-- The coefficient of `x` in the numerator. -/
  p1 : ℤ
  /-- The constant of the numerator. -/
  p0 : ℤ
  /-- The coefficient of `x` in the denominator. -/
  q1 : ℤ
  /-- The constant of the denominator. -/
  q0 : ℤ

/-- Precomposition with `x ↦ a + 1/x`. -/
def Mob.step (a : ℤ) : Mob → Mob
  | ⟨p1, p0, q1, q0⟩ => ⟨a * p1 + q1, a * p0 + q0, p1, p0⟩

/-- The Moebius map of `cfEval as`. -/
def mob : List ℤ → Mob
  | [] => ⟨1, 0, 0, 1⟩
  | a :: as => (mob as).step a

theorem cfEval_eq_mob {as : List ℤ} (has : ∀ a ∈ as, 0 ≤ a) {x : ℚ} (hx : 0 < x) :
    0 < (mob as).p1 * x + (mob as).p0 ∧ 0 < (mob as).q1 * x + (mob as).q0 ∧
      cfEval as x = ((mob as).p1 * x + (mob as).p0) / ((mob as).q1 * x + (mob as).q0) := by
  induction as with
  | nil => simp [mob, cfEval, hx]
  | cons a as ih =>
    have ha : (0 : ℚ) ≤ a := by exact_mod_cast has a (by simp)
    obtain ⟨h1, h2, h3⟩ := ih fun b hb => has b (by simp [hb])
    simp only [mob, cfEval]
    rw [h3]
    generalize mob as = m at h1 h2 ⊢
    obtain ⟨p1, p0, q1, q0⟩ := m
    simp only [Mob.step] at h1 h2 ⊢
    push_cast
    refine ⟨by nlinarith, h1, ?_⟩
    field_simp
    ring

end KAM.Planetary.LG00.CF

end
