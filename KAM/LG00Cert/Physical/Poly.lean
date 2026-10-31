/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# LG00-PHYS: a verified sparse polynomial normal form

Exact rational polynomials in seven real variables `x₀, …, x₆`, as lists of terms
`(coefficient, monomial)`, with kernel-friendly operations (`Nat.blt`/`Nat.beq` comparisons of
exponents, exact `ℚ` coefficients) and their evaluation `Poly.eval`. Every operation is proved to
commute with `eval` for arbitrary (unsorted) inputs; sortedness, which the operations preserve for
the lexicographic order, only makes the normal form fully collected.

The reduction `Poly.reduce` rewrites `x₃² = 1 - x₂²`, `x₅² = 1 - x₄²` and `x₆² = 2`
(`Env.Rel`: `x₂, x₃` and `x₄, x₅` are cosine–sine pairs, `x₆ = √2`). The decision procedure
`Poly.eval_eq_of_check`: if the reduced difference `reduce (p - q)` has only zero coefficients
(`Poly.isZero`, decided by the kernel), then `p` and `q` agree at every point satisfying the
relations. This carries the 69-monomial identity `lg00_ham_identity`.
-/

@[expose] public section

namespace KAM.LG00Cert.Physical

/-! ### Monomials -/

/-- A monomial `x₀^e₀ ⋯ x₆^e₆` in seven variables. -/
structure Mono where
  e0 : ℕ
  e1 : ℕ
  e2 : ℕ
  e3 : ℕ
  e4 : ℕ
  e5 : ℕ
  e6 : ℕ

/-- Values `x₀, …, x₆` of the seven variables. -/
structure Env where
  x0 : ℝ
  x1 : ℝ
  x2 : ℝ
  x3 : ℝ
  x4 : ℝ
  x5 : ℝ
  x6 : ℝ

/-- The constant monomial. -/
def Mono.one : Mono := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- The product of monomials (exponents add). -/
def Mono.mul (m n : Mono) : Mono :=
  ⟨m.e0 + n.e0, m.e1 + n.e1, m.e2 + n.e2, m.e3 + n.e3, m.e4 + n.e4, m.e5 + n.e5, m.e6 + n.e6⟩

/-- The value of a monomial. -/
def Mono.eval (m : Mono) (x : Env) : ℝ :=
  x.x0 ^ m.e0 * x.x1 ^ m.e1 * x.x2 ^ m.e2 * x.x3 ^ m.e3 * x.x4 ^ m.e4 * x.x5 ^ m.e5 *
    x.x6 ^ m.e6

theorem Mono.eval_one (x : Env) : Mono.one.eval x = 1 := by
  simp [Mono.one, Mono.eval]

theorem Mono.eval_mul (m n : Mono) (x : Env) : (m.mul n).eval x = m.eval x * n.eval x := by
  simp only [Mono.mul, Mono.eval, pow_add]
  ring

/-- Three-way comparison of naturals through `Nat.blt` and `Nat.beq` (kernel-accelerated). -/
def natCmp (a b : ℕ) : Ordering :=
  bif Nat.blt a b then .lt else bif Nat.beq a b then .eq else .gt

theorem natCmp_eq {a b : ℕ} (h : natCmp a b = .eq) : a = b := by
  unfold natCmp at h
  cases h1 : Nat.blt a b <;> cases h2 : Nat.beq a b <;> simp_all [Nat.beq_eq]

/-- The lexicographic comparison of exponent vectors (a monomial order). -/
def Mono.cmp (m n : Mono) : Ordering :=
  (natCmp m.e0 n.e0).then <| (natCmp m.e1 n.e1).then <| (natCmp m.e2 n.e2).then <|
    (natCmp m.e3 n.e3).then <| (natCmp m.e4 n.e4).then <| (natCmp m.e5 n.e5).then <|
      natCmp m.e6 n.e6

theorem then_eq_eq {a b : Ordering} (h : a.then b = .eq) : a = .eq ∧ b = .eq := by
  cases a <;> simp_all [Ordering.then]

theorem Mono.cmp_eq {m n : Mono} (h : Mono.cmp m n = .eq) : m = n := by
  unfold Mono.cmp at h
  obtain ⟨h0, h⟩ := then_eq_eq h
  obtain ⟨h1, h⟩ := then_eq_eq h
  obtain ⟨h2, h⟩ := then_eq_eq h
  obtain ⟨h3, h⟩ := then_eq_eq h
  obtain ⟨h4, h⟩ := then_eq_eq h
  obtain ⟨h5, h6⟩ := then_eq_eq h
  cases m; cases n
  simp only [Mono.mk.injEq]
  exact ⟨natCmp_eq h0, natCmp_eq h1, natCmp_eq h2, natCmp_eq h3, natCmp_eq h4, natCmp_eq h5,
    natCmp_eq h6⟩

/-! ### Polynomials -/

/-- A polynomial: a list of terms `(c, m)` denoting `Σ c · m`. -/
abbrev Poly : Type := List (ℚ × Mono)

/-- The value of a polynomial. -/
def Poly.eval (p : Poly) (x : Env) : ℝ :=
  (p.map fun t => (t.1 : ℝ) * t.2.eval x).sum

@[simp] theorem Poly.eval_nil (x : Env) : Poly.eval [] x = 0 := rfl

@[simp] theorem Poly.eval_cons (t : ℚ × Mono) (p : Poly) (x : Env) :
    Poly.eval (t :: p) x = (t.1 : ℝ) * t.2.eval x + Poly.eval p x := by
  simp [Poly.eval]

/-- The constant `q` (no term when `q = 0`). -/
def Poly.const (q : ℚ) : Poly := if q = 0 then [] else [(q, Mono.one)]

@[simp] theorem Poly.eval_const (q : ℚ) (x : Env) : (Poly.const q).eval x = q := by
  unfold Poly.const
  split_ifs with h <;> simp [h, Mono.eval_one]

/-- The scalar multiple `c • p`. -/
def Poly.scale (c : ℚ) (p : Poly) : Poly :=
  if c = 0 then [] else p.map fun t => (c * t.1, t.2)

theorem Poly.eval_scale (c : ℚ) (p : Poly) (x : Env) :
    (Poly.scale c p).eval x = c * p.eval x := by
  unfold Poly.scale
  split_ifs with h
  · simp [h]
  · induction p with
    | nil => simp
    | cons t p ih =>
      simp only [List.map_cons, Poly.eval_cons, ih, Rat.cast_mul]
      ring

/-- One step of `Poly.merge`: merge `a :: p` into the second list, given the merge `rec` of `p`.
Equal monomials are combined and zero sums are dropped. -/
def Poly.mergeAux (a : ℚ × Mono) (p : Poly) (rec : Poly → Poly) : Poly → Poly
  | [] => a :: p
  | b :: q =>
    match Mono.cmp a.2 b.2 with
    | .lt => a :: rec (b :: q)
    | .gt => b :: Poly.mergeAux a p rec q
    | .eq => if a.1 + b.1 = 0 then rec q else (a.1 + b.1, a.2) :: rec q

/-- The sum of two polynomials, by merging (sorted inputs give a sorted, collected output). -/
def Poly.merge : Poly → Poly → Poly
  | [], q => q
  | a :: p, q => Poly.mergeAux a p (Poly.merge p) q

theorem Poly.eval_mergeAux (a : ℚ × Mono) (p : Poly) (rec : Poly → Poly) (x : Env)
    (hrec : ∀ r, (rec r).eval x = p.eval x + r.eval x) :
    ∀ q, (Poly.mergeAux a p rec q).eval x = Poly.eval (a :: p) x + q.eval x := by
  intro q
  induction q with
  | nil => simp [Poly.mergeAux]
  | cons b q ih =>
    unfold Poly.mergeAux
    split
    · simp only [Poly.eval_cons, hrec]
      ring
    · simp only [Poly.eval_cons, ih]
      ring
    · next h =>
      have hm := Mono.cmp_eq h
      split_ifs with h0
      · rw [hrec]
        simp only [Poly.eval_cons, hm]
        have : (a.1 : ℝ) + b.1 = 0 := by exact_mod_cast h0
        linear_combination (-(b.2.eval x)) * this
      · simp only [Poly.eval_cons, hrec, hm, Rat.cast_add]
        ring

theorem Poly.eval_merge (p q : Poly) (x : Env) :
    (Poly.merge p q).eval x = p.eval x + q.eval x := by
  induction p generalizing q with
  | nil => simp [Poly.merge]
  | cons a p ih => exact Poly.eval_mergeAux a p _ x ih q

/-- Multiplication of every term of `q` by the term `a` (preserves the monomial order). -/
def Poly.shift (a : ℚ × Mono) (q : Poly) : Poly :=
  q.map fun b => (a.1 * b.1, a.2.mul b.2)

theorem Poly.eval_shift (a : ℚ × Mono) (q : Poly) (x : Env) :
    (Poly.shift a q).eval x = a.1 * a.2.eval x * q.eval x := by
  induction q with
  | nil => simp [Poly.shift]
  | cons b q ih =>
    simp only [Poly.shift, List.map_cons, Poly.eval_cons, Rat.cast_mul, Mono.eval_mul] at ih ⊢
    rw [ih]
    ring

/-- The product of two polynomials. -/
def Poly.mul (p q : Poly) : Poly :=
  p.foldr (fun a acc => Poly.merge (Poly.shift a q) acc) []

theorem Poly.eval_mul (p q : Poly) (x : Env) : (Poly.mul p q).eval x = p.eval x * q.eval x := by
  induction p with
  | nil => simp [Poly.mul]
  | cons a p ih =>
    simp only [Poly.mul, List.foldr_cons] at ih ⊢
    rw [Poly.eval_merge, Poly.eval_shift, ih, Poly.eval_cons]
    ring

/-- The power `p ^ n`. -/
def Poly.pow (p : Poly) : ℕ → Poly
  | 0 => Poly.const 1
  | n + 1 => Poly.mul (Poly.pow p n) p

theorem Poly.eval_pow (p : Poly) (n : ℕ) (x : Env) : (Poly.pow p n).eval x = p.eval x ^ n := by
  induction n with
  | zero => simp [Poly.pow]
  | succ n ih => rw [Poly.pow, Poly.eval_mul, ih, pow_succ]

/-- The difference `p - q`. -/
def Poly.sub (p q : Poly) : Poly := Poly.merge p (Poly.scale (-1) q)

theorem Poly.eval_sub (p q : Poly) (x : Env) : (Poly.sub p q).eval x = p.eval x - q.eval x := by
  rw [Poly.sub, Poly.eval_merge, Poly.eval_scale]
  push_cast
  ring

/-! ### Reduction modulo the relations and the zero check -/

/-- The relations: `x₂² + x₃² = 1`, `x₄² + x₅² = 1` (two cosine–sine pairs) and `x₆² = 2`. -/
def Env.Rel (x : Env) : Prop :=
  x.x2 ^ 2 + x.x3 ^ 2 = 1 ∧ x.x4 ^ 2 + x.x5 ^ 2 = 1 ∧ x.x6 ^ 2 = 2

/-- `1 - x₂²`. -/
def Poly.oneSubSq2 : Poly := Poly.merge (Poly.const 1) [(-1, ⟨0, 0, 2, 0, 0, 0, 0⟩)]

/-- `1 - x₄²`. -/
def Poly.oneSubSq4 : Poly := Poly.merge (Poly.const 1) [(-1, ⟨0, 0, 0, 0, 2, 0, 0⟩)]

/-- The reduced form of a monomial: `x₃^(2q+r) = x₃^r (1 - x₂²)^q`, likewise `x₅`, and
`x₆^(2q+r) = 2^q x₆^r`. -/
def Poly.reduceMono (m : Mono) : Poly :=
  Poly.mul (Poly.mul [((2 : ℚ) ^ (m.e6 / 2), ⟨m.e0, m.e1, m.e2, m.e3 % 2, m.e4, m.e5 % 2,
    m.e6 % 2⟩)] (Poly.pow Poly.oneSubSq2 (m.e3 / 2))) (Poly.pow Poly.oneSubSq4 (m.e5 / 2))

theorem pow_split {a b : ℝ} (h : a ^ 2 = b) (e : ℕ) : a ^ e = a ^ (e % 2) * b ^ (e / 2) := by
  rw [← h, ← pow_mul, ← pow_add, Nat.mod_add_div]

theorem Poly.eval_reduceMono (m : Mono) {x : Env} (hx : x.Rel) :
    (Poly.reduceMono m).eval x = m.eval x := by
  obtain ⟨h1, h2, h3⟩ := hx
  have e3 := pow_split (a := x.x3) (b := 1 - x.x2 ^ 2) (by linarith) m.e3
  have e5 := pow_split (a := x.x5) (b := 1 - x.x4 ^ 2) (by linarith) m.e5
  have e6 := pow_split h3 m.e6
  have hs2 : Poly.oneSubSq2.eval x = 1 - x.x2 ^ 2 := by
    simp [Poly.oneSubSq2, Poly.eval_merge, Mono.eval]
    ring
  have hs4 : Poly.oneSubSq4.eval x = 1 - x.x4 ^ 2 := by
    simp [Poly.oneSubSq4, Poly.eval_merge, Mono.eval]
    ring
  rw [Poly.reduceMono, Poly.eval_mul, Poly.eval_mul, Poly.eval_pow, Poly.eval_pow, hs2, hs4]
  simp only [Poly.eval_cons, Poly.eval_nil, Mono.eval]
  rw [e3, e5, e6]
  push_cast
  ring

/-- The reduction of a polynomial modulo `Env.Rel`. -/
def Poly.reduce (p : Poly) : Poly :=
  p.foldr (fun t acc => Poly.merge (Poly.scale t.1 (Poly.reduceMono t.2)) acc) []

theorem Poly.eval_reduce (p : Poly) {x : Env} (hx : x.Rel) : (Poly.reduce p).eval x = p.eval x := by
  induction p with
  | nil => simp [Poly.reduce]
  | cons t p ih =>
    simp only [Poly.reduce, List.foldr_cons] at ih ⊢
    rw [Poly.eval_merge, Poly.eval_scale, Poly.eval_reduceMono t.2 hx, ih, Poly.eval_cons]

/-- All coefficients vanish. -/
def Poly.isZero (p : Poly) : Bool := p.all fun t => decide (t.1 = 0)

theorem Poly.eval_eq_zero_of_isZero {p : Poly} (h : p.isZero = true) (x : Env) : p.eval x = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [Poly.isZero, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Poly.eval_cons, h.1, ih h.2]
    simp

/-- **The decision procedure.** If the reduced difference `reduce (p - q)` has only zero
coefficients, `p` and `q` agree at every point satisfying the relations. -/
theorem Poly.eval_eq_of_check {p q : Poly} (h : (Poly.reduce (Poly.sub p q)).isZero = true)
    {x : Env} (hx : x.Rel) : p.eval x = q.eval x := by
  have := Poly.eval_eq_zero_of_isZero h x
  rw [Poly.eval_reduce _ hx, Poly.eval_sub] at this
  linarith

end KAM.LG00Cert.Physical
