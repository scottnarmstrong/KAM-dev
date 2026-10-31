/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Physical.Poly
public import KAM.LG00Cert.Ham
public import KAM.LG00Cert.Model

/-!
# LG00-PHYS: both sides of the Hamiltonian identity as polynomials

At a real point `(θ, a)` with positive actions `I_j = I_c,j + ℓ a_j`, both sides of
`lg00_ham_identity` are polynomials in the seven variables (`lg00Env θ a`)

* `x₀ = σ₀`, `x₁ = σ₁` with `σ_j = √(1 + (ℓ/I_c,j) a_j) = √(I_j/I_c,j)`,
* `x₂, x₃ = cos 2πθ₀, sin 2πθ₀` and `x₄, x₅ = cos 2πθ₁, sin 2πθ₁`,
* `x₆ = √2`,

which satisfy `Env.Rel` (`lg00Env_rel`). The left side: `reify` maps the certificate's `HamExpr`
node by node (`a_j = (I_c,j/ℓ)(σ_j² - 1)`, the modes `cos 2π(k·θ)` by the angle-addition
recursion `cosSinN`, the square roots `√(1 + (ℓ/I_c,j) a_j) = σ_j`), with soundness
`reify_sound`. The right side: `rhsPoly`, LG00's table (11) at `ξ = Q⁻ᵀX`, `η = QY` with
`X_j = s_j σ_j cos 2πθ_j √2`, `Y_j = s_j σ_j sin 2πθ_j √2` (`s_j = √(I_c,j)`, exactly rational,
`lg00S`), with soundness `eval_rhsPoly`. The kernel check `hamCheck` is in
`KAM/LG00Cert/Physical/HamIdentity.lean`.

`reify_nonvanishing` also gives the holomorphy domain of the certificate's Hamiltonian at the real
positive-action points (used by the physical corollary).
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert.Physical

open KAM KAM.Certificate

/-! ### The environment -/

/-- The value `σ_j` of the variable `x_j`, `j = 0, 1`. -/
def Env.sig (x : Env) (j : Fin 2) : ℝ := if j.val = 0 then x.x0 else x.x1

/-- The ratio `ℓ / I_c,j` of the square-root nodes `√(1 + (ℓ/I_c,j) a_j)`. -/
def lg00X0 (j : Fin 2) : ℚ := lg00Ell / lg00Ic j

/-- The environment of the real point `(θ, a)`. -/
def lg00Env (θ a : Fin 2 → ℝ) : Env :=
  ⟨Real.sqrt (1 + (lg00X0 0 : ℝ) * a 0), Real.sqrt (1 + (lg00X0 1 : ℝ) * a 1),
    Real.cos (2 * Real.pi * θ 0), Real.sin (2 * Real.pi * θ 0),
    Real.cos (2 * Real.pi * θ 1), Real.sin (2 * Real.pi * θ 1), Real.sqrt 2⟩

theorem lg00Env_rel (θ a : Fin 2 → ℝ) : (lg00Env θ a).Rel :=
  ⟨Real.cos_sq_add_sin_sq _, Real.cos_sq_add_sin_sq _, Real.sq_sqrt (by norm_num)⟩

theorem lg00Env_sig (θ a : Fin 2 → ℝ) (j : Fin 2) :
    (lg00Env θ a).sig j = Real.sqrt (1 + (lg00X0 j : ℝ) * a j) := by
  fin_cases j <;> rfl

theorem lg00Ic_pos (j : Fin 2) : (0 : ℝ) < lg00Ic j := by
  fin_cases j <;> simp [lg00Ic]

theorem lg00Ell_pos : (0 : ℝ) < lg00Ell := by
  simp [lg00Ell]

/-- `1 + (ℓ/I_c,j) a_j = I_j / I_c,j`. -/
theorem one_add_lg00X0_mul (a : Fin 2 → ℝ) (j : Fin 2) :
    1 + (lg00X0 j : ℝ) * a j = lg00Act a j / lg00Ic j := by
  have := (lg00Ic_pos j).ne'
  simp only [lg00X0, lg00Act, Rat.cast_div]
  field_simp

theorem one_add_lg00X0_pos {a : Fin 2 → ℝ} (hpos : ∀ j, 0 < lg00Act a j) (j : Fin 2) :
    0 < 1 + (lg00X0 j : ℝ) * a j := by
  rw [one_add_lg00X0_mul]
  exact div_pos (hpos j) (lg00Ic_pos j)

theorem lg00Env_sig_sq {a : Fin 2 → ℝ} (θ : Fin 2 → ℝ) (hpos : ∀ j, 0 < lg00Act a j)
    (j : Fin 2) : (lg00Env θ a).sig j ^ 2 = 1 + (lg00X0 j : ℝ) * a j := by
  rw [lg00Env_sig, Real.sq_sqrt (one_add_lg00X0_pos hpos j).le]

/-! ### Trigonometric modes -/

/-- One angle-addition step: `(cos (n+1)φ, sin (n+1)φ)` from `(cos nφ, sin nφ)` and
`(c, s) = (cos φ, sin φ)`. -/
def cosSinStep (cs : Poly × Poly) (c s : Poly) : Poly × Poly :=
  (Poly.sub (Poly.mul cs.1 c) (Poly.mul cs.2 s), Poly.merge (Poly.mul cs.2 c) (Poly.mul cs.1 s))

/-- `(cos nφ, sin nφ)` as polynomials in `c = cos φ`, `s = sin φ`. -/
def cosSinN (c s : Poly) : ℕ → Poly × Poly
  | 0 => (Poly.const 1, [])
  | n + 1 => cosSinStep (cosSinN c s n) c s

theorem eval_cosSinN {c s : Poly} {x : Env} {φ : ℝ} (hc : c.eval x = Real.cos φ)
    (hs : s.eval x = Real.sin φ) (n : ℕ) :
    (cosSinN c s n).1.eval x = Real.cos (n * φ) ∧ (cosSinN c s n).2.eval x = Real.sin (n * φ) := by
  induction n with
  | zero => simp [cosSinN]
  | succ n ih =>
    simp only [cosSinN, cosSinStep, Poly.eval_sub, Poly.eval_merge, Poly.eval_mul, ih.1, ih.2,
      hc, hs]
    push_cast
    rw [add_mul, one_mul, Real.cos_add, Real.sin_add]
    constructor <;> ring

/-- `(cos kφ, sin kφ)` for an integer `k`. -/
def cosSinZ (c s : Poly) : ℤ → Poly × Poly
  | .ofNat n => cosSinN c s n
  | .negSucc n => ((cosSinN c s (n + 1)).1, Poly.scale (-1) (cosSinN c s (n + 1)).2)

theorem eval_cosSinZ {c s : Poly} {x : Env} {φ : ℝ} (hc : c.eval x = Real.cos φ)
    (hs : s.eval x = Real.sin φ) (k : ℤ) :
    (cosSinZ c s k).1.eval x = Real.cos (k * φ) ∧ (cosSinZ c s k).2.eval x = Real.sin (k * φ) := by
  cases k with
  | ofNat n =>
    simpa [cosSinZ] using eval_cosSinN hc hs n
  | negSucc n =>
    have h := eval_cosSinN hc hs (n + 1)
    simp only [cosSinZ, Poly.eval_scale, h.1, h.2, Int.cast_negSucc]
    push_cast
    rw [neg_mul, Real.cos_neg, Real.sin_neg]
    constructor <;> ring

/-- The polynomial `x_i` of a single monomial. -/
def Poly.ofMono (m : Mono) : Poly := [(1, m)]

@[simp] theorem Poly.eval_ofMono (m : Mono) (x : Env) : (Poly.ofMono m).eval x = m.eval x := by
  simp [Poly.ofMono]

/-- `cos 2π(k₀θ₀ + k₁θ₁)` as a polynomial in `x₂, …, x₅`. -/
def cosModePoly (k : CertKey) : Poly :=
  Poly.sub
    (Poly.mul (cosSinZ (Poly.ofMono ⟨0, 0, 1, 0, 0, 0, 0⟩) (Poly.ofMono ⟨0, 0, 0, 1, 0, 0, 0⟩)
        (certKeyFun 2 k 0)).1
      (cosSinZ (Poly.ofMono ⟨0, 0, 0, 0, 1, 0, 0⟩) (Poly.ofMono ⟨0, 0, 0, 0, 0, 1, 0⟩)
        (certKeyFun 2 k 1)).1)
    (Poly.mul (cosSinZ (Poly.ofMono ⟨0, 0, 1, 0, 0, 0, 0⟩) (Poly.ofMono ⟨0, 0, 0, 1, 0, 0, 0⟩)
        (certKeyFun 2 k 0)).2
      (cosSinZ (Poly.ofMono ⟨0, 0, 0, 0, 1, 0, 0⟩) (Poly.ofMono ⟨0, 0, 0, 0, 0, 1, 0⟩)
        (certKeyFun 2 k 1)).2)

theorem eval_cosModePoly (θ a : Fin 2 → ℝ) (k : CertKey) :
    (cosModePoly k).eval (lg00Env θ a) =
      Real.cos (2 * Real.pi * ((certKeyFun 2 k 0 : ℝ) * θ 0 + (certKeyFun 2 k 1 : ℝ) * θ 1)) := by
  have h0 := eval_cosSinZ (c := Poly.ofMono ⟨0, 0, 1, 0, 0, 0, 0⟩)
    (s := Poly.ofMono ⟨0, 0, 0, 1, 0, 0, 0⟩) (x := lg00Env θ a) (φ := 2 * Real.pi * θ 0)
    (by simp [Mono.eval, lg00Env]) (by simp [Mono.eval, lg00Env]) (certKeyFun 2 k 0)
  have h1 := eval_cosSinZ (c := Poly.ofMono ⟨0, 0, 0, 0, 1, 0, 0⟩)
    (s := Poly.ofMono ⟨0, 0, 0, 0, 0, 1, 0⟩) (x := lg00Env θ a) (φ := 2 * Real.pi * θ 1)
    (by simp [Mono.eval, lg00Env]) (by simp [Mono.eval, lg00Env]) (certKeyFun 2 k 1)
  rw [cosModePoly, Poly.eval_sub, Poly.eval_mul, Poly.eval_mul, h0.1, h0.2, h1.1, h1.2,
    ← Real.cos_add]
  congr 1
  ring

/-! ### The left side: reification of `HamExpr` -/

/-- The index `j` of a square-root operand `1 + (ℓ/I_c,j) a_j`, if the operand has this form. -/
def sqrtIdx (e : HamExpr 2) : Option (Fin 2) :=
  match e with
  | .add (.const q) (.mul (.const y) (.action j)) =>
    if q = 1 ∧ y = lg00X0 j then some j else none
  | _ => none

theorem sqrtIdx_spec {e : HamExpr 2} {j : Fin 2} (h : sqrtIdx e = some j) :
    e = .add (.const 1) (.mul (.const (lg00X0 j)) (.action j)) := by
  unfold sqrtIdx at h
  split at h
  · split_ifs at h with hq
    obtain ⟨rfl, rfl⟩ := hq
    cases h
    rfl
  · simp at h

/-- The monomial `σ_j`. -/
def sigMono (j : Fin 2) : Mono :=
  if j.val = 0 then ⟨1, 0, 0, 0, 0, 0, 0⟩ else ⟨0, 1, 0, 0, 0, 0, 0⟩

theorem eval_sigMono (j : Fin 2) (x : Env) : (sigMono j).eval x = x.sig j := by
  fin_cases j <;> simp [sigMono, Env.sig, Mono.eval]

/-- The action `a_j = (I_c,j/ℓ)(σ_j² - 1)`. -/
def actionPoly (j : Fin 2) : Poly :=
  Poly.merge (Poly.const (-(lg00Ic j / lg00Ell)))
    [(lg00Ic j / lg00Ell, (sigMono j).mul (sigMono j))]

theorem eval_actionPoly {a : Fin 2 → ℝ} (θ : Fin 2 → ℝ) (hpos : ∀ j, 0 < lg00Act a j)
    (j : Fin 2) : (actionPoly j).eval (lg00Env θ a) = a j := by
  have hsq := lg00Env_sig_sq θ hpos j
  have hI := (lg00Ic_pos j).ne'
  have hl := lg00Ell_pos.ne'
  simp only [actionPoly, Poly.eval_merge, Poly.eval_const, Poly.eval_cons, Poly.eval_nil,
    Mono.eval_mul, eval_sigMono, lg00X0, Rat.cast_div, Rat.cast_neg] at hsq ⊢
  rw [← sq, hsq]
  field_simp
  ring

/-- **The reification of the certificate's `HamExpr`**: constants, actions, cosine modes, sums,
products, powers and the square roots `√(1 + (ℓ/I_c,j) a_j)`; `none` on any other node. -/
def reify : HamExpr 2 → Option Poly
  | .const q => some (Poly.const q)
  | .action j => some (actionPoly j)
  | .cosMode k => some (cosModePoly k)
  | .add a b => (reify a).bind fun p => (reify b).map (Poly.merge p)
  | .mul a b => (reify a).bind fun p => (reify b).map (Poly.mul p)
  | .pow a m => (reify a).map fun p => Poly.pow p m
  | .sqrt a => (sqrtIdx a).map fun j => Poly.ofMono (sigMono j)
  | _ => none

/-- The square root of a nonnegative real, as the certificate's `sqrtE`. -/
theorem sqrtE_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : sqrtE (r : ℂ) = (Real.sqrt r : ℂ) := by
  rcases hr.eq_or_lt with h | h
  · subst h
    simp [sqrtE]
  · have hc : ¬ ((r : ℂ).im = 0 ∧ (r : ℂ).re ≤ 0) := by simp [h.not_ge]
    simp only [sqrtE, hc, ↓reduceIte]
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow h.le]
    norm_num

/-- **Soundness of `reify`** at a real point with positive actions. -/
theorem reify_sound {a : Fin 2 → ℝ} (θ : Fin 2 → ℝ) (hpos : ∀ j, 0 < lg00Act a j) :
    ∀ (e : HamExpr 2) (p : Poly), reify e = some p →
      e.eval (fun j => (θ j : ℂ), fun j => (a j : ℂ)) = ((p.eval (lg00Env θ a) : ℝ) : ℂ) := by
  intro e
  induction e with
  | const q =>
    intro p hp
    simp only [reify, Option.some.injEq] at hp
    subst hp
    simp [HamExpr.eval]
  | pi => intro p hp; simp [reify] at hp
  | action j =>
    intro p hp
    simp only [reify, Option.some.injEq] at hp
    subst hp
    simp [HamExpr.eval, eval_actionPoly θ hpos j]
  | cosMode k =>
    intro p hp
    simp only [reify, Option.some.injEq] at hp
    subst hp
    rw [eval_cosModePoly, Complex.ofReal_cos]
    simp only [HamExpr.eval, modePhase, Fin.sum_univ_two]
    push_cast
    ring_nf
  | sinMode k => intro p hp; simp [reify] at hp
  | add a b iha ihb =>
    intro p hp
    simp only [reify, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
    obtain ⟨pa, ha, pb, hb, rfl⟩ := hp
    simp [HamExpr.eval, iha pa ha, ihb pb hb, Poly.eval_merge]
  | mul a b iha ihb =>
    intro p hp
    simp only [reify, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
    obtain ⟨pa, ha, pb, hb, rfl⟩ := hp
    simp [HamExpr.eval, iha pa ha, ihb pb hb, Poly.eval_mul]
  | div a b _ _ => intro p hp; simp [reify] at hp
  | pow a m iha =>
    intro p hp
    simp only [reify, Option.map_eq_some_iff] at hp
    obtain ⟨pa, ha, rfl⟩ := hp
    simp [HamExpr.eval, iha pa ha, Poly.eval_pow]
  | exp a _ => intro p hp; simp [reify] at hp
  | sin a _ => intro p hp; simp [reify] at hp
  | cos a _ => intro p hp; simp [reify] at hp
  | sqrt a _ =>
    intro p hp
    simp only [reify, Option.map_eq_some_iff] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [sqrtIdx_spec hj]
    have h0 := (one_add_lg00X0_pos hpos j).le
    simp only [HamExpr.eval, Poly.eval_ofMono, eval_sigMono, lg00Env_sig]
    rw [← sqrtE_ofReal_of_nonneg h0]
    push_cast
    rfl

/-- The open set where both square-root operands have positive real part. -/
def lg00SqrtDomain : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ)) :=
  {z | ∀ j : Fin 2, 0 < (1 + ((lg00X0 j : ℚ) : ℂ) * z.2 j).re}

/-- A reifiable expression has no division and only the square roots `√(1 + (ℓ/I_c,j) a_j)`, so
it is `NonvanishingOn` the square-root domain. -/
theorem reify_nonvanishing :
    ∀ (e : HamExpr 2) (p : Poly), reify e = some p → e.NonvanishingOn lg00SqrtDomain := by
  intro e
  induction e with
  | const q => intro _ _; trivial
  | pi => intro _ _; trivial
  | action j => intro _ _; trivial
  | cosMode k => intro _ _; trivial
  | sinMode k => intro _ _; trivial
  | add a b iha ihb =>
    intro p hp
    simp only [reify, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
    obtain ⟨pa, ha, pb, hb, rfl⟩ := hp
    exact ⟨iha pa ha, ihb pb hb⟩
  | mul a b iha ihb =>
    intro p hp
    simp only [reify, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
    obtain ⟨pa, ha, pb, hb, rfl⟩ := hp
    exact ⟨iha pa ha, ihb pb hb⟩
  | div a b _ _ => intro p hp; simp [reify] at hp
  | pow a m iha =>
    intro p hp
    simp only [reify, Option.map_eq_some_iff] at hp
    obtain ⟨pa, ha, rfl⟩ := hp
    exact iha pa ha
  | exp a _ => intro p hp; simp [reify] at hp
  | sin a _ => intro p hp; simp [reify] at hp
  | cos a _ => intro p hp; simp [reify] at hp
  | sqrt a _ =>
    intro p hp
    simp only [reify, Option.map_eq_some_iff] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [sqrtIdx_spec hj]
    refine ⟨⟨trivial, trivial, trivial⟩, fun z hz => ?_⟩
    simpa [HamExpr.eval] using hz j

/-! ### The right side: LG00's table at `ξ = Q⁻ᵀX`, `η = QY` -/

/-- `s_j = √(I_c,j)` (exactly rational: `I_c = (s₁², s₂²)`). -/
def lg00S (j : Fin 2) : ℚ := if j.val = 0 then 253 / 10000 else 91141 / 5000000

theorem lg00S_sq (j : Fin 2) : (lg00S j : ℝ) ^ 2 = lg00Ic j := by
  fin_cases j <;> simp [lg00S, lg00Ic] <;> norm_num

theorem lg00S_nonneg (j : Fin 2) : (0 : ℝ) ≤ lg00S j := by
  fin_cases j <;> simp [lg00S] <;> norm_num

/-- The monomial `σ_j cos 2πθ_j √2` (`X_j = s_j σ_j cos 2πθ_j √2`). -/
def xMono (j : Fin 2) : Mono :=
  if j.val = 0 then ⟨1, 0, 1, 0, 0, 0, 1⟩ else ⟨0, 1, 0, 0, 1, 0, 1⟩

/-- The monomial `σ_j sin 2πθ_j √2` (`Y_j = s_j σ_j sin 2πθ_j √2`). -/
def yMono (j : Fin 2) : Mono :=
  if j.val = 0 then ⟨1, 0, 0, 1, 0, 0, 1⟩ else ⟨0, 1, 0, 0, 0, 1, 1⟩

/-- `√(2 I_j) = s_j σ_j √2`. -/
theorem sqrt_two_act {a : Fin 2 → ℝ} (θ : Fin 2 → ℝ) (hpos : ∀ j, 0 < lg00Act a j) (j : Fin 2) :
    Real.sqrt (2 * lg00Act a j) = lg00S j * (lg00Env θ a).sig j * Real.sqrt 2 := by
  have hsig : 0 ≤ (lg00Env θ a).sig j := by rw [lg00Env_sig]; exact Real.sqrt_nonneg _
  have hsq := lg00Env_sig_sq θ hpos j
  have hI := (lg00Ic_pos j).ne'
  have hact : lg00Act a j = (lg00S j : ℝ) ^ 2 * (lg00Env θ a).sig j ^ 2 := by
    rw [hsq, lg00S_sq, one_add_lg00X0_mul]
    field_simp
  rw [hact, show 2 * ((lg00S j : ℝ) ^ 2 * (lg00Env θ a).sig j ^ 2) =
    (lg00S j * (lg00Env θ a).sig j * Real.sqrt 2) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring]
  exact Real.sqrt_sq (mul_nonneg (mul_nonneg (lg00S_nonneg j) hsig) (Real.sqrt_nonneg 2))

theorem eval_xMono (θ a : Fin 2 → ℝ) (j : Fin 2) :
    (xMono j).eval (lg00Env θ a) =
      (lg00Env θ a).sig j * Real.cos (2 * Real.pi * θ j) * Real.sqrt 2 := by
  fin_cases j <;> simp [xMono, Mono.eval, Env.sig, lg00Env]

theorem eval_yMono (θ a : Fin 2 → ℝ) (j : Fin 2) :
    (yMono j).eval (lg00Env θ a) =
      (lg00Env θ a).sig j * Real.sin (2 * Real.pi * θ j) * Real.sqrt 2 := by
  fin_cases j <;> simp [yMono, Mono.eval, Env.sig, lg00Env]

/-- `ξ_i = Σ_k (Q⁻ᵀ)_{ik} X_k`. -/
def xiPoly (i : Fin 2) : Poly :=
  Poly.merge [(lg00QinvT i 0 * lg00S 0, xMono 0)] [(lg00QinvT i 1 * lg00S 1, xMono 1)]

/-- `η_i = Σ_k Q_{ik} Y_k`. -/
def etaPoly (i : Fin 2) : Poly :=
  Poly.merge [(lg00Q i 0 * lg00S 0, yMono 0)] [(lg00Q i 1 * lg00S 1, yMono 1)]

theorem eval_xiPoly {a : Fin 2 → ℝ} (θ : Fin 2 → ℝ) (hpos : ∀ j, 0 < lg00Act a j) (i : Fin 2) :
    (xiPoly i).eval (lg00Env θ a) = lg00Xi θ a i := by
  simp only [xiPoly, Poly.eval_merge, Poly.eval_cons, Poly.eval_nil, eval_xMono, lg00Xi,
    Fin.sum_univ_two, lg00X, sqrt_two_act θ hpos, Rat.cast_mul]
  ring

theorem eval_etaPoly {a : Fin 2 → ℝ} (θ : Fin 2 → ℝ) (hpos : ∀ j, 0 < lg00Act a j) (i : Fin 2) :
    (etaPoly i).eval (lg00Env θ a) = lg00Eta θ a i := by
  simp only [etaPoly, Poly.eval_merge, Poly.eval_cons, Poly.eval_nil, eval_yMono, lg00Eta,
    Fin.sum_univ_two, lg00Y, sqrt_two_act θ hpos, Rat.cast_mul]
  ring

/-- The polynomial `Σ c u₀^{i₁} u₁^{i₂} v₀^{j₁} v₁^{j₂}` of a coefficient table. -/
def tablePoly (T : List (ℚ × ℕ × ℕ × ℕ × ℕ)) (u0 u1 v0 v1 : Poly) : Poly :=
  T.foldr (fun t acc => Poly.merge (Poly.scale t.1 (Poly.mul (Poly.mul (Poly.mul
    (Poly.pow u0 t.2.1) (Poly.pow u1 t.2.2.1)) (Poly.pow v0 t.2.2.2.1))
      (Poly.pow v1 t.2.2.2.2))) acc) []

theorem eval_tablePoly (T : List (ℚ × ℕ × ℕ × ℕ × ℕ)) (u0 u1 v0 v1 : Poly) (x : Env) :
    (tablePoly T u0 u1 v0 v1).eval x =
      (T.map fun t => (t.1 : ℝ) * u0.eval x ^ t.2.1 * u1.eval x ^ t.2.2.1 *
        v0.eval x ^ t.2.2.2.1 * v1.eval x ^ t.2.2.2.2).sum := by
  induction T with
  | nil => simp [tablePoly]
  | cons t T ih =>
    simp only [tablePoly, List.foldr_cons] at ih ⊢
    rw [Poly.eval_merge, Poly.eval_scale, ih]
    simp only [Poly.eval_mul, Poly.eval_pow, List.map_cons, List.sum_cons]
    ring

/-- **The right side**: `(κ/ℓ) H₁₁(Q⁻ᵀX, QY)` as a polynomial. -/
def rhsPoly : Poly :=
  Poly.scale (lg00Kappa / lg00Ell) (tablePoly lg00H11Table (xiPoly 0) (xiPoly 1) (etaPoly 0)
    (etaPoly 1))

theorem eval_rhsPoly {a : Fin 2 → ℝ} (θ : Fin 2 → ℝ) (hpos : ∀ j, 0 < lg00Act a j) :
    rhsPoly.eval (lg00Env θ a) =
      ((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 (lg00Xi θ a) (lg00Eta θ a) := by
  rw [rhsPoly, Poly.eval_scale, eval_tablePoly, eval_xiPoly θ hpos, eval_xiPoly θ hpos,
    eval_etaPoly θ hpos, eval_etaPoly θ hpos]
  rfl

/-- **The kernel check** of the identity: the reified certificate Hamiltonian minus `rhsPoly`
reduces to zero modulo `Env.Rel`. -/
def hamCheck : Bool :=
  match reify lg00Ham with
  | some P => (Poly.reduce (Poly.sub P rhsPoly)).isZero
  | none => false

end KAM.LG00Cert.Physical
