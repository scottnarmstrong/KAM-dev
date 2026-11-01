/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.Packed.JetWit

/-!
# Taylor × Fourier models: semantics and algebra (`HD11964-PILOT.md` §7, new layer item 1)

A function `f(θ, u)` of the fast angles `θ ∈ T_ρ` (the complex strip) and of the local slow
variables `u` (normalised so that the cell's polydisc is the closed unit polydisc `D(1)`) is
modelled by a Taylor polynomial in `u` with Fourier coefficient functions and one global
remainder:

`TFRep n d ρ M mons φ r f`: `‖f θ u - Σ_{i<M} φ_i(θ) u^{mons i}‖ ≤ r` on `T_ρ × D(1)`.

The coefficient functions `φ_i` are enclosed one by one by packed nodes (`JEnc`, the jet nodes of
`KAM/CertificateSharp/Packed/`), so a model is streamed coefficient by coefficient and never held
whole by one process. This file is the algebra of the global remainder:

* sums, negation and complex scalars (`TFRep.add`, `TFRep.neg`, `TFRep.smul`);
* the **truncated jet product** (`TFRep.mul`): the coefficient `k` of the product is
  `Σ_{(i,j) ∈ pg k} φ_i ψ_j`, and every pair `(i, j)` not listed for any `k` (the list `tl`) goes
  into the remainder with the coefficient bounds of its factors. The table is checked once:
  `pgOk` (each listed pair adds up to its monomial) and `partOk` (the listed and truncated pairs are
  every pair `i, j < M` exactly once, by one bitmask);
* single monomials (constants, slow variables) (`TFRep.mono`);
* the residual witnesses of `inv` and `sqrt` (`TFRep.inv`, `TFRep.sqrt`);
* the sup bound on a sub-polydisc `D(s)`, `s ≤ 1` (`TFRep.norm_le`), which gives the per-cell
  bounds.
-/

@[expose] public noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Certificate Complex

/-! ### Monomials and the polydisc -/

/-- The monomial `∏_{j<d} u_j^{m_j}` of the exponent list `m` (missing entries are `0`). -/
def monoVal {d : ℕ} (m : List ℕ) (u : Fin d → ℂ) : ℂ := ∏ j : Fin d, u j ^ m.getD j 0

/-- The degree `Σ_{j<d} m_j`. -/
def monoDeg (d : ℕ) (m : List ℕ) : ℕ := ∑ j : Fin d, m.getD j 0

/-- `c = a + b` on the first `d` entries (decidable). -/
def monoSumOk (d : ℕ) (a b c : List ℕ) : Bool :=
  (List.range d).all fun j => c.getD j 0 == a.getD j 0 + b.getD j 0

theorem monoVal_of_sumOk {d : ℕ} {a b c : List ℕ} (h : monoSumOk d a b c = true)
    (u : Fin d → ℂ) : monoVal c u = monoVal a u * monoVal b u := by
  unfold monoVal
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [monoSumOk, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [h j j.isLt, pow_add]

/-- The closed polydisc of radius `s`. -/
def polyDisc (d : ℕ) (s : ℝ) : Set (Fin d → ℂ) := {u | ∀ j, ‖u j‖ ≤ s}

theorem norm_monoVal_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s) {u : Fin d → ℂ} (hu : u ∈ polyDisc d s)
    (m : List ℕ) : ‖monoVal m u‖ ≤ s ^ monoDeg d m := by
  unfold monoVal monoDeg
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  gcongr with j
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hu j) _

theorem norm_monoVal_le_one {d : ℕ} {u : Fin d → ℂ} (hu : u ∈ polyDisc d 1) (m : List ℕ) :
    ‖monoVal m u‖ ≤ 1 := by
  simpa using norm_monoVal_le zero_le_one hu m

theorem polyDisc_mono {d : ℕ} {s t : ℝ} (hst : s ≤ t) {u : Fin d → ℂ} (hu : u ∈ polyDisc d s) :
    u ∈ polyDisc d t :=
  fun j => (hu j).trans hst

/-! ### Representations -/

/-- The Taylor polynomial `Σ_{i<M} φ_i(θ) u^{mons i}`. -/
def tfPoly {n d : ℕ} (M : ℕ) (mons : ℕ → List ℕ) (φ : ℕ → (Fin n → ℂ) → ℂ) (θ : Fin n → ℂ)
    (u : Fin d → ℂ) : ℂ :=
  ∑ i ∈ Finset.range M, φ i θ * monoVal (mons i) u

/-- `f` is within `r` of the Taylor polynomial with coefficient functions `φ` on
`T_ρ × D(1)`. -/
def TFRep (n d : ℕ) (ρ : ℝ) (M : ℕ) (mons : ℕ → List ℕ) (φ : ℕ → (Fin n → ℂ) → ℂ) (r : ℝ)
    (f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ) : Prop :=
  ∀ θ ∈ complexStrip n ρ, ∀ u ∈ polyDisc d 1, ‖f θ u - tfPoly M mons φ θ u‖ ≤ r

/-- Bounds of the coefficient functions on the strip. -/
def CoefBd (n : ℕ) (ρ : ℝ) (M : ℕ) (φ : ℕ → (Fin n → ℂ) → ℂ) (a : ℕ → ℝ) : Prop :=
  ∀ i < M, ∀ θ ∈ complexStrip n ρ, ‖φ i θ‖ ≤ a i

variable {n d M : ℕ} {ρ : ℝ} {mons : ℕ → List ℕ}

theorem tfPoly_norm_le {φ : ℕ → (Fin n → ℂ) → ℂ} {a : ℕ → ℝ} (hb : CoefBd n ρ M φ a)
    {θ : Fin n → ℂ} (hθ : θ ∈ complexStrip n ρ) {s : ℝ} (hs : 0 ≤ s) {u : Fin d → ℂ}
    (hu : u ∈ polyDisc d s) :
    ‖tfPoly M mons φ θ u‖ ≤ ∑ i ∈ Finset.range M, a i * s ^ monoDeg d (mons i) := by
  unfold tfPoly
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hai := hb i (Finset.mem_range.mp hi) θ hθ
  rw [norm_mul]
  exact mul_le_mul hai (norm_monoVal_le hs hu _) (norm_nonneg _) ((norm_nonneg _).trans hai)

theorem tfPoly_norm_le_one {φ : ℕ → (Fin n → ℂ) → ℂ} {a : ℕ → ℝ} (hb : CoefBd n ρ M φ a)
    {θ : Fin n → ℂ} (hθ : θ ∈ complexStrip n ρ) {u : Fin d → ℂ} (hu : u ∈ polyDisc d 1) :
    ‖tfPoly M mons φ θ u‖ ≤ ∑ i ∈ Finset.range M, a i := by
  simpa using tfPoly_norm_le (mons := mons) hb hθ zero_le_one hu

/-- **The per-cell bound**: on `T_ρ × D(s)`, `s ≤ 1`. -/
theorem TFRep.norm_le {φ : ℕ → (Fin n → ℂ) → ℂ} {r : ℝ} {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (h : TFRep n d ρ M mons φ r f) {a : ℕ → ℝ} (hb : CoefBd n ρ M φ a) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) {θ : Fin n → ℂ} (hθ : θ ∈ complexStrip n ρ) {u : Fin d → ℂ}
    (hu : u ∈ polyDisc d s) :
    ‖f θ u‖ ≤ ∑ i ∈ Finset.range M, a i * s ^ monoDeg d (mons i) + r := by
  have h1 := h θ hθ u (polyDisc_mono hs1 hu)
  have h2 := tfPoly_norm_le (mons := mons) hb hθ hs0 hu
  calc ‖f θ u‖ = ‖tfPoly M mons φ θ u + (f θ u - tfPoly M mons φ θ u)‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h2 h1)

theorem TFRep.mono_rad {φ : ℕ → (Fin n → ℂ) → ℂ} {r r' : ℝ}
    {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (h : TFRep n d ρ M mons φ r f) (hr : r ≤ r') :
    TFRep n d ρ M mons φ r' f :=
  fun θ hθ u hu => (h θ hθ u hu).trans hr

theorem TFRep.congr {φ : ℕ → (Fin n → ℂ) → ℂ} {r : ℝ} {f g : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (h : TFRep n d ρ M mons φ r f)
    (hfg : ∀ θ ∈ complexStrip n ρ, ∀ u ∈ polyDisc d 1, f θ u = g θ u) :
    TFRep n d ρ M mons φ r g :=
  fun θ hθ u hu => by rw [← hfg θ hθ u hu]; exact h θ hθ u hu

/-- Equal coefficient functions on the strip give the same polynomial. -/
theorem TFRep.congr_coef {φ ψ : ℕ → (Fin n → ℂ) → ℂ} {r : ℝ}
    {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (h : TFRep n d ρ M mons φ r f)
    (hφ : ∀ i < M, ∀ θ ∈ complexStrip n ρ, φ i θ = ψ i θ) : TFRep n d ρ M mons ψ r f := by
  intro θ hθ u hu
  have : tfPoly M mons φ θ u = tfPoly M mons ψ θ u :=
    Finset.sum_congr rfl fun i hi => by rw [hφ i (Finset.mem_range.mp hi) θ hθ]
  rw [← this]
  exact h θ hθ u hu

/-- **Sum.** -/
theorem TFRep.add {φ ψ : ℕ → (Fin n → ℂ) → ℂ} {r s : ℝ} {f g : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hf : TFRep n d ρ M mons φ r f) (hg : TFRep n d ρ M mons ψ s g) :
    TFRep n d ρ M mons (fun i θ => φ i θ + ψ i θ) (r + s) (fun θ u => f θ u + g θ u) := by
  intro θ hθ u hu
  have e : f θ u + g θ u - tfPoly M mons (fun i θ => φ i θ + ψ i θ) θ u =
      (f θ u - tfPoly M mons φ θ u) + (g θ u - tfPoly M mons ψ θ u) := by
    simp only [tfPoly, add_mul, Finset.sum_add_distrib]
    ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (hf θ hθ u hu) (hg θ hθ u hu))

/-- **Negation.** -/
theorem TFRep.neg {φ : ℕ → (Fin n → ℂ) → ℂ} {r : ℝ} {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hf : TFRep n d ρ M mons φ r f) :
    TFRep n d ρ M mons (fun i θ => -φ i θ) r (fun θ u => -f θ u) := by
  intro θ hθ u hu
  have e : -f θ u - tfPoly M mons (fun i θ => -φ i θ) θ u = -(f θ u - tfPoly M mons φ θ u) := by
    simp only [tfPoly, neg_mul, Finset.sum_neg_distrib]
    ring
  rw [e, norm_neg]
  exact hf θ hθ u hu

/-- **Complex scalar.** -/
theorem TFRep.smul {φ : ℕ → (Fin n → ℂ) → ℂ} {r : ℝ} {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hf : TFRep n d ρ M mons φ r f) (c : ℂ) :
    TFRep n d ρ M mons (fun i θ => c * φ i θ) (‖c‖ * r) (fun θ u => c * f θ u) := by
  intro θ hθ u hu
  have e : c * f θ u - tfPoly M mons (fun i θ => c * φ i θ) θ u =
      c * (f θ u - tfPoly M mons φ θ u) := by
    simp only [tfPoly, mul_sub, Finset.mul_sum, mul_assoc]
  rw [e, norm_mul]
  exact mul_le_mul_of_nonneg_left (hf θ hθ u hu) (norm_nonneg _)

/-- **A single monomial** `h(θ) u^{mons k}` (a constant, a slow variable): exact. -/
theorem TFRep.mono {k : ℕ} (hk : k < M) (h : (Fin n → ℂ) → ℂ) :
    TFRep n d ρ M mons (fun i θ => if i = k then h θ else 0) 0
      (fun θ u => h θ * monoVal (mons k) u) := by
  intro θ _ u _
  have : tfPoly M mons (fun i θ => if i = k then h θ else 0) θ u = h θ * monoVal (mons k) u := by
    unfold tfPoly
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (fun h' => absurd
      (Finset.mem_range.mpr hk) h')]
    simp
  rw [this, sub_self, norm_zero]

/-! ### The pair table of the truncated product -/

/-- The code `i M + j` of a pair. -/
def pairCode (M : ℕ) (p : ℕ × ℕ) : ℕ := p.1 * M + p.2

/-- The bitmask of a list of codes, failing on a repeated code. -/
def bitsAcc : List ℕ → ℕ → Option ℕ
  | [], acc => some acc
  | c :: cs, acc => if acc.testBit c then none else bitsAcc cs (acc ||| (1 <<< c))

/-- **The partition check**: every pair of `l` has both entries `< M`, and the codes of `l` are the
`M²` codes `< M²`, each once. -/
def partOk (M : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  l.all (fun p => decide (p.1 < M) && decide (p.2 < M)) &&
    bitsAcc (l.map (pairCode M)) 0 == some (2 ^ (M * M) - 1)

/-- Every listed pair of output `k` adds up to the monomial `k` (decidable, once per table). -/
def pgOk (d M : ℕ) (mons : ℕ → List ℕ) (pg : ℕ → List (ℕ × ℕ)) : Bool :=
  (List.range M).all fun k => (pg k).all fun p => monoSumOk d (mons p.1) (mons p.2) (mons k)

theorem bitsAcc_spec : ∀ {cs : List ℕ} {acc r : ℕ}, bitsAcc cs acc = some r →
    cs.Nodup ∧ (∀ c ∈ cs, acc.testBit c = false) ∧
      ∀ t, r.testBit t = (acc.testBit t || decide (t ∈ cs))
  | [], acc, r, h => by
    simp only [bitsAcc, Option.some.injEq] at h
    subst h
    simp
  | c :: cs, acc, r, h => by
    simp only [bitsAcc] at h
    split_ifs at h with hc
    obtain ⟨hnd, hfree, hbits⟩ := bitsAcc_spec h
    have hset : ∀ t, (acc ||| (1 <<< c)).testBit t = (acc.testBit t || decide (t = c)) := by
      intro t
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases htc : t = c
      · subst htc
        simp
      · have hct : c ≠ t := fun h => htc h.symm
        simp only [hct, htc, decide_false]
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, ?_, fun t => ?_⟩
    · have := hfree c hm
      rw [hset c] at this
      simp at this
    · intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hm
      · simpa using hc
      · have := hfree c' hm
        rw [hset c'] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.1
    · rw [hbits t, hset t]
      by_cases htc : t = c <;> simp [htc]

theorem pairCode_div {M : ℕ} {p : ℕ × ℕ} (hp : p.2 < M) : pairCode M p / M = p.1 := by
  unfold pairCode
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp, zero_add]

theorem pairCode_mod {M : ℕ} {p : ℕ × ℕ} (hp : p.2 < M) : pairCode M p % M = p.2 := by
  unfold pairCode
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]

theorem sum_range_mul {R : Type*} [AddCommMonoid R] (M : ℕ) (h : ℕ → R) :
    ∑ t ∈ Finset.range (M * M), h t = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, h (i * M + j) :=
    by
  suffices H : ∀ I, ∑ t ∈ Finset.range (I * M), h t =
      ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range M, h (i * M + j) from H M
  intro I
  induction I with
  | zero => simp
  | succ I ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- **A partition by `partOk`**: a sum over the list is the double sum over all pairs. -/
theorem partOk_sum {R : Type*} [AddCommMonoid R] {l : List (ℕ × ℕ)} (h : partOk M l = true)
    (c : ℕ × ℕ → R) :
    (l.map c).sum = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, c (i, j) := by
  simp only [partOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hlt, hbits⟩ := h
  obtain ⟨hnd, -, hset⟩ := bitsAcc_spec hbits
  have hmem : ∀ t, t ∈ l.map (pairCode M) ↔ t ∈ List.range (M * M) := by
    intro t
    have := hset t
    rw [Nat.testBit_two_pow_sub_one, Nat.zero_testBit, Bool.false_or] at this
    rw [List.mem_range]
    exact ⟨fun ht => by simpa [ht] using this, fun ht => by simpa [ht] using this.symm⟩
  have hperm := (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr hmem
  let c' : ℕ → R := fun t => c (t / M, t % M)
  have hc : l.map c = (l.map (pairCode M)).map c' := by
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    have hp2 := (hlt p hp).2
    simp only [Function.comp_apply, c', pairCode_div hp2, pairCode_mod hp2]
  rw [hc, (hperm.map c').sum_eq, list_sum_map_range_eq, sum_range_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have e1 : (i * M + j) / M = i := pairCode_div (p := (i, j)) hj'
  have e2 : (i * M + j) % M = j := pairCode_mod (p := (i, j)) hj'
  simp only [c', e1, e2]

theorem partOk_mem {l : List (ℕ × ℕ)} (h : partOk M l = true) {p : ℕ × ℕ} (hp : p ∈ l) :
    p.1 < M ∧ p.2 < M := by
  simp only [partOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1 p hp

/-! ### The truncated product -/

/-- The coefficient `k` of the truncated product: `Σ_{(i,j) ∈ pg k} φ_i ψ_j`. -/
def tfMulCoef (pg : ℕ → List (ℕ × ℕ)) (φ ψ : ℕ → (Fin n → ℂ) → ℂ) (k : ℕ) (θ : Fin n → ℂ) : ℂ :=
  ((pg k).map fun p => φ p.1 θ * ψ p.2 θ).sum

/-- The remainder of the truncated product. -/
def tfMulRad (M : ℕ) (tl : List (ℕ × ℕ)) (a b : ℕ → ℝ) (r s : ℝ) : ℝ :=
  (tl.map fun p => a p.1 * b p.2).sum + (∑ i ∈ Finset.range M, a i) * s +
    r * ((∑ j ∈ Finset.range M, b j) + s)

theorem norm_list_sum_map_le {β : Type*} (l : List β) (f : β → ℂ) :
    ‖(l.map f).sum‖ ≤ (l.map fun x => ‖f x‖).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add_right ih _)

theorem flatMap_sum {R : Type*} [AddCommMonoid R] (pg : ℕ → List (ℕ × ℕ)) (c : ℕ × ℕ → R) :
    ∀ K, (((List.range K).flatMap pg).map c).sum = ∑ k ∈ Finset.range K, ((pg k).map c).sum
  | 0 => by simp
  | K + 1 => by
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, flatMap_sum pg c K,
      Finset.sum_range_succ]
    simp

/-- **The truncated product.** -/
theorem TFRep.mul {pg : ℕ → List (ℕ × ℕ)} {tl : List (ℕ × ℕ)}
    (hpart : partOk M ((List.range M).flatMap pg ++ tl) = true) (hpg : pgOk d M mons pg = true)
    {φ ψ : ℕ → (Fin n → ℂ) → ℂ} {a b : ℕ → ℝ} {r s : ℝ}
    {f g : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} (hf : TFRep n d ρ M mons φ r f)
    (hg : TFRep n d ρ M mons ψ s g) (ha : CoefBd n ρ M φ a) (hb : CoefBd n ρ M ψ b) :
    TFRep n d ρ M mons (tfMulCoef pg φ ψ) (tfMulRad M tl a b r s)
      (fun θ u => f θ u * g θ u) := by
  intro θ hθ u hu
  let c : ℕ × ℕ → ℂ := fun p => φ p.1 θ * ψ p.2 θ * (monoVal (mons p.1) u * monoVal (mons p.2) u)
  -- the full product of the polynomials, regrouped by the table
  have hPQ : tfPoly M mons φ θ u * tfPoly M mons ψ θ u =
      tfPoly M mons (tfMulCoef pg φ ψ) θ u + (tl.map c).sum := by
    have h1 : tfPoly M mons φ θ u * tfPoly M mons ψ θ u =
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, c (i, j) := by
      simp only [tfPoly, Finset.sum_mul_sum, c]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1, ← partOk_sum hpart c, List.map_append, List.sum_append, flatMap_sum]
    congr 1
    unfold tfPoly tfMulCoef
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    simp only [pgOk, List.all_eq_true, List.mem_range] at hpg
    rw [monoVal_of_sumOk (hpg k (Finset.mem_range.mp hk) p hp) u]
  have hPa := tfPoly_norm_le_one (mons := mons) ha hθ hu
  have hQb := tfPoly_norm_le_one (mons := mons) hb hθ hu
  have hfr := hf θ hθ u hu
  have hgs := hg θ hθ u hu
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hgs
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hfr
  have htl : ‖(tl.map c).sum‖ ≤ (tl.map fun p => a p.1 * b p.2).sum := by
    refine (norm_list_sum_map_le tl c).trans (List.sum_le_sum fun p hp => ?_)
    · have hm := partOk_mem hpart (List.mem_append_right _ hp)
      have ha' := ha p.1 hm.1 θ hθ
      have hb' := hb p.2 hm.2 θ hθ
      simp only [c, norm_mul]
      have hm1 := norm_monoVal_le_one hu (mons p.1)
      have hm2 := norm_monoVal_le_one hu (mons p.2)
      have h0a : 0 ≤ a p.1 := (norm_nonneg _).trans ha'
      have h0b : 0 ≤ b p.2 := (norm_nonneg _).trans hb'
      calc ‖φ p.1 θ‖ * ‖ψ p.2 θ‖ * (‖monoVal (mons p.1) u‖ * ‖monoVal (mons p.2) u‖)
          ≤ a p.1 * b p.2 * (1 * 1) := by gcongr
        _ = a p.1 * b p.2 := by ring
  set P := tfPoly M mons φ θ u
  set Q := tfPoly M mons ψ θ u
  have hsplit : f θ u * g θ u - tfPoly M mons (tfMulCoef pg φ ψ) θ u =
      (tl.map c).sum + P * (g θ u - Q) + (f θ u - P) * g θ u := by
    rw [show tfPoly M mons (tfMulCoef pg φ ψ) θ u = P * Q - (tl.map c).sum by rw [hPQ]; ring]
    ring
  have hg' : ‖g θ u‖ ≤ (∑ j ∈ Finset.range M, b j) + s := by
    calc ‖g θ u‖ = ‖Q + (g θ u - Q)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hQb hgs)
  rw [hsplit]
  unfold tfMulRad
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add htl ?_)) ?_)
  · rw [norm_mul]
    exact mul_le_mul hPa hgs (norm_nonneg _) ((norm_nonneg _).trans hPa)
  · rw [norm_mul]
    exact mul_le_mul hfr hg' (norm_nonneg _) hr0

/-- Bounds of the product's coefficients from bounds of its factors. -/
theorem CoefBd.mulCoef {pg : ℕ → List (ℕ × ℕ)} {φ ψ : ℕ → (Fin n → ℂ) → ℂ} {a b : ℕ → ℝ}
    (hpg : ∀ k < M, ∀ p ∈ pg k, p.1 < M ∧ p.2 < M) (ha : CoefBd n ρ M φ a)
    (hb : CoefBd n ρ M ψ b) :
    CoefBd n ρ M (tfMulCoef pg φ ψ) (fun k => ((pg k).map fun p => a p.1 * b p.2).sum) := by
  intro k hk θ hθ
  refine (norm_list_sum_map_le _ _).trans (List.sum_le_sum fun p hp => ?_)
  · have hm := hpg k hk p hp
    simp only [norm_mul]
    have ha' := ha p.1 hm.1 θ hθ
    exact mul_le_mul ha' (hb p.2 hm.2 θ hθ) (norm_nonneg _) ((norm_nonneg _).trans ha')

/-! ### Residual witnesses -/

/-- **`inv`**: a polynomial candidate `y` with `‖1 - f y‖ ≤ δ ≤ c < 1` and `‖y‖ ≤ Y` encloses `1/f`
with the remainder `Y δ / (1 - c)`. -/
theorem TFRep.inv {φ : ℕ → (Fin n → ℂ) → ℂ} {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} {δ c Y : ℝ}
    (hres : ∀ θ ∈ complexStrip n ρ, ∀ u ∈ polyDisc d 1,
      ‖1 - f θ u * tfPoly M mons φ θ u‖ ≤ δ)
    (hδ : δ ≤ c) (hc : c < 1)
    (hY : ∀ θ ∈ complexStrip n ρ, ∀ u ∈ polyDisc d 1, ‖tfPoly M mons φ θ u‖ ≤ Y) :
    TFRep n d ρ M mons φ (Y * δ / (1 - c)) (fun θ u => (f θ u)⁻¹) := by
  intro θ hθ u hu
  have h := Packed.inv_sub_le (hres θ hθ u hu) hδ hc
  refine h.trans ?_
  have hpos : 0 < 1 - c := by linarith
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hres θ hθ u hu)
  rw [div_le_div_iff_of_pos_right hpos]
  exact mul_le_mul_of_nonneg_right (hY θ hθ u hu) hδ0

/-- **`sqrt`**: a polynomial candidate `y` with `Re f > 0`, `Re y ≥ s₀ > 0` and `‖y² - f‖ ≤ δ`
encloses `sqrtE f` with the remainder `δ / s₀`. -/
theorem TFRep.sqrt {φ : ℕ → (Fin n → ℂ) → ℂ} {f : (Fin n → ℂ) → (Fin d → ℂ) → ℂ} {δ s0 : ℝ}
    (hf : ∀ θ ∈ complexStrip n ρ, ∀ u ∈ polyDisc d 1, 0 < (f θ u).re)
    (hs : ∀ θ ∈ complexStrip n ρ, ∀ u ∈ polyDisc d 1, s0 ≤ (tfPoly M mons φ θ u).re)
    (hs0 : 0 < s0)
    (hres : ∀ θ ∈ complexStrip n ρ, ∀ u ∈ polyDisc d 1,
      ‖tfPoly M mons φ θ u ^ 2 - f θ u‖ ≤ δ) :
    TFRep n d ρ M mons φ (δ / s0) (fun θ u => sqrtE (f θ u)) :=
  fun θ hθ u hu => Packed.sqrtE_sub_le (hf θ hθ u hu) (hs θ hθ u hu) hs0 (hres θ hθ u hu)

/-- A positive real part from a disc around a positive constant. -/
theorem re_pos_of_norm_sub_lt {z : ℂ} {c : ℝ} (h : ‖z - c‖ < c) : 0 < z.re := by
  have := abs_re_le_norm (z - c)
  simp only [sub_re, ofReal_re] at this
  have := neg_abs_le (z.re - c)
  linarith

/-- A lower bound of the real part from a disc around a constant. -/
theorem re_ge_of_norm_sub_le {z : ℂ} {c s0 : ℝ} (h : ‖z - c‖ ≤ c - s0) : s0 ≤ z.re := by
  have := abs_re_le_norm (z - c)
  simp only [sub_re, ofReal_re] at this
  have := neg_abs_le (z.re - c)
  linarith

end KAM.CertificateSharp.PackedTF
