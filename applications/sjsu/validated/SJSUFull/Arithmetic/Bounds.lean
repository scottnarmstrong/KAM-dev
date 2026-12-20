/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Std

/-!
Scalar comparison for the error in a transported frame.

Only the rational comparison sequence is treated here. Relating it to
an orbit requires the analytic one-step estimate and the integer checks.
A tick is one quarter year. No log or foreign function enters this file.
-/

public section
namespace SJSUComparison

/-- A nonnegative quadratic increment evaluated at a radius. -/
@[expose] def increment (a b c x : Rat) : Rat := a + b*x + c*(x*x)

private theorem addMono {x y u v : Rat} (h : x ≤ y) (k : u ≤ v) : x + u ≤ y + v :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr k)

private theorem mulMono {x y u v : Rat} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (h : x ≤ y) (k : u ≤ v) : x * u ≤ y * v :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h hu)
    (Rat.mul_le_mul_of_nonneg_left k (Rat.le_trans hx h))

private theorem scaled {a b c R x d H : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hd : 0 ≤ d) (hdH : d ≤ H) (h : x*d ≤ R*H) :
    increment a b c x * (d*d) ≤ increment a b c R * (H*H) := by
  have hn := Rat.mul_nonneg hx hd
  calc
    _ = a*(d*d) + b*(x*d*d) + c*(x*d*(x*d)) := by unfold increment; grind
    _ ≤ a*(H*H) + b*(R*H*H) + c*(R*H*(R*H)) :=
      addMono (addMono (Rat.mul_le_mul_of_nonneg_left (mulMono hd hd hdH hdH) ha)
        (Rat.mul_le_mul_of_nonneg_left (mulMono hn hd h hdH) hb))
        (Rat.mul_le_mul_of_nonneg_left (mulMono hn hn h h) hc)
    _ = _ := by unfold increment; grind

/-- One step of the rational comparison after clearing denominators. -/
theorem weightedStep {a b c R x y d H : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hd : 1 ≤ d) (hdH : d ≤ H) (h : x*d ≤ R*H)
    (hcst : increment a b c R * H ≤ R) (step : y ≤ x + increment a b c x) :
    y * (d-1) ≤ R*H := by
  have hd0 : 0 ≤ d := by grind
  have hD : 0 ≤ increment a b c x :=
    Rat.add_nonneg (Rat.add_nonneg ha (Rat.mul_nonneg hb hx))
      (Rat.mul_nonneg hc (Rat.mul_nonneg hx hx))
  have hs : increment a b c x * (d*d) ≤ R*H := by
    apply Rat.le_trans (scaled ha hb hc hx hd0 hdH h)
    rw [← Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_right hcst (Rat.le_trans hd0 hdH)
  have he : 0 ≤ d-1 := by grind
  apply Rat.le_of_mul_le_mul_right (c := d) _ (by grind)
  calc
    _ ≤ (x + increment a b c x) * (d-1) * d :=
      Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right step he) hd0
    _ = (x*d)*(d-1) + increment a b c x * ((d-1)*d) := by grind
    _ ≤ (R*H)*(d-1) + R*H := by
      apply addMono (Rat.mul_le_mul_of_nonneg_right h he)
      apply Rat.le_trans _ hs
      exact Rat.mul_le_mul_of_nonneg_left
        (Rat.mul_le_mul_of_nonneg_right (by grind) hd0) hD
    _ = _ := by grind

/-- A rational upper sequence, with its step requirement needed only inside the tube. -/
theorem millionYearComparison {a b c R : Rat} (x : Nat → Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcst : increment a b c R * 4040000 ≤ R)
    (init : x 0 ≤ R) (nonneg : ∀ n, 0 ≤ x n)
    (step : ∀ n, n < 4000000 → x n ≤ 101*R → x (n+1) ≤ x n + increment a b c (x n)) :
    ∀ n, n ≤ 4000000 → x n ≤ 101*R := by
  have aux (n : Nat) (hn : n ≤ 4000000)
      (h : x n * (4040000 - n) ≤ R*4040000) : x n ≤ 101*R := by
    have hc' : (n : Rat) ≤ 4000000 := Rat.natCast_le_natCast.mpr hn
    apply Rat.le_of_mul_le_mul_right (c := 40000) _ (by decide)
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (b := 4040000-n) (by grind) (nonneg n))
    grind
  have bound (n : Nat) (hn : n ≤ 4000000) : x n * (4040000 - n) ≤ R*4040000 := by
    induction n with
    | zero =>
      rw [show (4040000 : Rat) - ((0 : Nat) : Rat) = 4040000 by decide +kernel]
      exact Rat.mul_le_mul_of_nonneg_right init (by decide : (0 : Rat) ≤ 4040000)
    | succ n ih =>
      have hi := ih (Nat.le_of_succ_le hn)
      have hc' : ((n+1 : Nat) : Rat) ≤ 4000000 := Rat.natCast_le_natCast.mpr hn
      have hn' := Rat.natCast_nonneg (a := n)
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide] at hc' ⊢
      rw [show (4040000 : Rat) - ((n : Rat) + 1) = 4040000 - (n : Rat) - 1 by grind]
      exact weightedStep ha hb hc (nonneg n) (by grind) (by grind) hi hcst
        (step n hn (aux n (Nat.le_of_succ_le hn) hi))
  exact fun n hn => aux n hn (bound n hn)

/-- Uniform one-step constants. Fields are the dimension of phase space,
the row-norm error of the frame equation and the quadratic coefficient. -/
structure Parameters where
  K : Rat
  D : Rat
  Q : Rat

@[expose] def planar : Parameters := ⟨12, 2/10^16, 1⟩
@[expose] def spatial : Parameters := ⟨18, 4/10^16, 2⟩
@[expose] def u : Rat := 1/2^160
@[expose] def v : Rat := 1/2^96
@[expose] def E : Rat := 2/10^32
@[expose] def C : Rat := 12000000
@[expose] def position (x : Rat) : Rat := 8*x + E/30
@[expose] def delta (p : Parameters) (x : Rat) : Rat :=
  C * (4/15 * (E + p.D*x + p.Q*(position x * position x)) + 2*u + 2*p.K*v*x)
@[expose] def constCoeff (p : Parameters) : Rat :=
  C * (4/15 * (E + p.Q*(E/30 * (E/30))) + 2*u)
@[expose] def linearCoeff (p : Parameters) : Rat :=
  C * (4/15 * (p.D + 16*p.Q*(E/30)) + 2*p.K*v)
@[expose] def quadCoeff (p : Parameters) : Rat :=
  C * (4/15 * (64 * p.Q))

theorem expand (p : Parameters) (x : Rat) :
    delta p x = increment (constCoeff p) (linearCoeff p) (quadCoeff p) x := by
  unfold delta position increment constCoeff linearCoeff quadCoeff
  grind

/-- All arithmetic hypotheses for the quarter-year comparison. -/
@[expose] def feasible (p : Parameters) (ρ R : Rat) : Prop :=
  0 ≤ constCoeff p ∧ 0 ≤ linearCoeff p ∧ 0 ≤ quadCoeff p ∧
  C * (ρ+u) ≤ R ∧ delta p R * 4040000 ≤ R ∧
  6 * (101*R) < 1 / 10^12 ∧ position (101*R) < 1/100

theorem planarConstants : feasible planar (1 / 10^22) (12001 / 10^19) := by
  unfold feasible
  decide +kernel

theorem spatialConstants : feasible spatial (5 / 10^23) (6001 / 10^19) := by
  unfold feasible
  decide +kernel

theorem compareSequence {p : Parameters} {ρ R : Rat} (h : feasible p ρ R) (x : Nat → Rat)
    (init : x 0 ≤ C * (ρ+u)) (nonneg : ∀ n, 0 ≤ x n)
    (step : ∀ n, n < 4000000 → x n ≤ 101*R → x (n+1) ≤ x n + delta p (x n)) :
    ∀ n, n ≤ 4000000 → x n ≤ 101*R ∧ 6*x n < 1/10^12 ∧ position (x n) < 1/100 := by
  obtain ⟨ha,hb,hc,hi,hd,hv,hq⟩ := h
  rw [expand] at hd
  have bound := millionYearComparison x ha hb hc hd (Rat.le_trans init hi) nonneg
    (by intro n hn hx; rw [← expand]; exact step n hn hx)
  intro n hn
  have hx := bound n hn
  exact ⟨hx, by grind, by unfold position at hq ⊢; grind⟩

/-- Uniform rational comparison sequence. Its large values of the index
are handled by induction without expanding the recursion. -/
@[expose] def majorant (p : Parameters) (ρ : Rat) : Nat → Rat
  | 0 => C * (ρ+u)
  | n+1 => majorant p ρ n + delta p (majorant p ρ n)

theorem majorantBounds {p : Parameters} {ρ R : Rat} (h : feasible p ρ R)
    (hi : 0 ≤ C * (ρ+u)) :
    ∀ n, n ≤ 4000000 → majorant p ρ n ≤ 101*R ∧
      6 * majorant p ρ n < 1 / 10^12 ∧ position (majorant p ρ n) < 1/100 := by
  apply compareSequence h
  · rw [majorant]
    exact Rat.le_refl
  · intro n
    induction n with
    | zero => exact hi
    | succ n ih =>
      rw [majorant, expand]
      exact Rat.add_nonneg ih (Rat.add_nonneg (Rat.add_nonneg h.1 (Rat.mul_nonneg h.2.1 ih))
        (Rat.mul_nonneg h.2.2.1 (Rat.mul_nonneg ih ih)))
  · intro n _ _
    rw [majorant]
    exact Rat.le_refl

/-- Only the scalar rational sequence associated with the planar error bound. -/
theorem planarMajorant :
    ∀ n, n ≤ 4000000 → majorant planar (1 / 10^22) n ≤ 101 * (12001 / 10^19) ∧
      6 * majorant planar (1 / 10^22) n < 1 / 10^12 ∧
      position (majorant planar (1 / 10^22) n) < 1/100 :=
  majorantBounds planarConstants (by decide +kernel)

/-- Only the scalar rational sequence associated with the spatial error bound. -/
theorem spatialMajorant :
    ∀ n, n ≤ 4000000 → majorant spatial (5 / 10^23) n ≤ 101 * (6001 / 10^19) ∧
      6 * majorant spatial (5 / 10^23) n < 1 / 10^12 ∧
      position (majorant spatial (5 / 10^23) n) < 1/100 :=
  majorantBounds spatialConstants (by decide +kernel)

/-- A version for time-dependent quadratic increments. The denominator
d drops by β, the loss per step evaluated at the single reference radius R. -/
theorem variableStep {a b c R x y d β : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hd : 0 < d) (hd1 : d ≤ 1) (hβ : 0 ≤ β) (hβd : β ≤ d)
    (h : x*d ≤ R) (hcst : increment a b c R ≤ R*β)
    (step : y ≤ x + increment a b c x) : y * (d-β) ≤ R := by
  have hd0 : 0 ≤ d := by grind
  have hD : 0 ≤ increment a b c x :=
    Rat.add_nonneg (Rat.add_nonneg ha (Rat.mul_nonneg hb hx))
      (Rat.mul_nonneg hc (Rat.mul_nonneg hx hx))
  have hs : increment a b c x * (d*d) ≤ R*β := by
    have hh := scaled ha hb hc hx hd0 hd1 (show x*d ≤ R*1 by simpa using h)
    simp only [Rat.mul_one] at hh
    exact Rat.le_trans hh hcst
  have he : 0 ≤ d-β := by grind
  apply Rat.le_of_mul_le_mul_right (c := d) _ hd
  calc
    _ ≤ (x + increment a b c x) * (d-β) * d :=
      Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right step he) hd0
    _ = (x*d)*(d-β) + increment a b c x * ((d-β)*d) := by grind
    _ ≤ R*(d-β) + R*β := by
      apply addMono (Rat.mul_le_mul_of_nonneg_right h he)
      apply Rat.le_trans _ hs
      exact Rat.mul_le_mul_of_nonneg_left
        (Rat.mul_le_mul_of_nonneg_right (by grind) hd0) hD
    _ = _ := by grind

/-- Rational comparison for block-dependent frame norms. If at most 9/10
of the reciprocal denominator is consumed, the radius grows by at most ten.
The coefficients and denominator may change at every step. -/
theorem variableComparison {R : Rat} (x d a b c : Nat → Rat) (N : Nat)
    (init : x 0 ≤ R) (nonneg : ∀ n, 0 ≤ x n) (start : d 0 = 1)
    (rangeD : ∀ n, n ≤ N → 1/10 ≤ d n ∧ d n ≤ 1)
    (drop : ∀ n, n < N → d (n+1) ≤ d n)
    (coeff : ∀ n, n < N → 0 ≤ a n ∧ 0 ≤ b n ∧ 0 ≤ c n)
    (cost : ∀ n, n < N → increment (a n) (b n) (c n) R ≤ R*(d n - d (n+1)))
    (step : ∀ n, n < N → x n ≤ 10*R →
      x (n+1) ≤ x n + increment (a n) (b n) (c n) (x n)) :
    ∀ n, n ≤ N → x n ≤ 10*R := by
  have aux (n : Nat) (hn : n ≤ N) (h : x n * d n ≤ R) : x n ≤ 10*R := by
    have t := Rat.mul_le_mul_of_nonneg_left (rangeD n hn).1 (nonneg n)
    grind
  have bound (n : Nat) (hn : n ≤ N) : x n * d n ≤ R := by
    induction n with
    | zero => simpa [start] using init
    | succ n ih =>
      have hn' := Nat.le_of_succ_le hn
      have hi := ih hn'
      obtain ⟨hl,hu⟩ := rangeD n hn'
      obtain ⟨ha,hb,hc⟩ := coeff n hn
      have hd := drop n hn
      have hnext := (rangeD (n+1) hn).1
      have he := variableStep (β := d n - d (n+1)) ha hb hc (nonneg n)
        (by grind) hu (by grind) (by grind) hi (cost n hn) (step n hn (aux n hn' hi))
      rw [show d n - (d n - d (n+1)) = d (n+1) by grind] at he
      exact he
  exact fun n hn => aux n hn (bound n hn)

end SJSUComparison
