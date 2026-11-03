/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.MajorPinMul

/-!
# The product of pinned majorant models (HD-RUNG2, M1; `mul_stmt` of v4)

`TFPinM.mul`: from `MulSpec` (v4) and the models of `f`, `g`, the model of `f g` with the
pinned output `xC`. The split, at real points:
`f g − pC = (pA pB − pC) + pA (g − pB) + pB (f − pA) + (f − pA)(g − pB)`;
the first term is a trigonometric polynomial (the pinning error of the degree-`≤ D` outputs plus
the truncated pairs, bounded by the degree-class convolutions through `partOk`), the other three
are `FMaj.mul` of the pinned polynomials (`FMaj.ofPin`) and the remainders.
-/

@[expose] public section

noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Certificate KAM.CertificateSharp.Packed KAM.Fourier

variable {n d M : ℕ} {mons : ℕ → List ℕ}

theorem mconv_ite_left (S : Finset (Fin n → ℤ)) (a b : (Fin n → ℤ) → ℝ) (k : Fin n → ℤ) :
    mconv S (fun l => if l ∈ S then a l else 0) b k = mconv S a b k :=
  Finset.sum_congr rfl fun l hl => by simp [hl]

theorem wl1_ite (q : ℕ) (S : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℝ) :
    wl1 q S (fun l => if l ∈ S then a l else 0) = wl1 q S a :=
  Finset.sum_congr rfl fun l hl => by simp [hl]

theorem monoSumOk_deg {a b c : List ℕ} (h : monoSumOk d a b c = true) :
    monoDeg d c = monoDeg d a + monoDeg d b := by
  simp only [monoSumOk, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  unfold monoDeg
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => h j j.isLt

/-- The truncated pairs, through `partOk`: their sum is the sum over all pairs of degree sum
above `D`. -/
theorem tl_sum_eq {D : ℕ} {pg : ℕ → List (ℕ × ℕ)} {tl : List (ℕ × ℕ)}
    (hpart : partOk M ((List.range M).flatMap pg ++ tl) = true) (hpg : pgOk d M mons pg = true)
    (hdeg : ∀ t < M, monoDeg d (mons t) ≤ D)
    (htl : ∀ p ∈ tl, D < monoDeg d (mons p.1) + monoDeg d (mons p.2)) (g : ℕ → ℕ → ℝ) :
    (tl.map fun p => g p.1 p.2).sum = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      if D < monoDeg d (mons i) + monoDeg d (mons j) then g i j else 0 := by
  classical
  have h := partOk_sum hpart (fun p => if D < monoDeg d (mons p.1) + monoDeg d (mons p.2)
    then g p.1 p.2 else 0)
  rw [List.map_append, List.sum_append, flatMap_sum] at h
  have h0 : ∀ k ∈ Finset.range M, ((pg k).map fun p => if D < monoDeg d (mons p.1) +
      monoDeg d (mons p.2) then g p.1 p.2 else 0).sum = 0 := by
    intro k hk
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    simp only [pgOk, List.all_eq_true, List.mem_range] at hpg
    have hs := monoSumOk_deg (hpg k (Finset.mem_range.mp hk) p hp)
    have hd := hdeg k (Finset.mem_range.mp hk)
    have hn : ¬ D < monoDeg d (mons p.1) + monoDeg d (mons p.2) := by omega
    simp [hn]
  rw [Finset.sum_eq_zero h0, zero_add] at h
  rw [← h]
  exact congrArg List.sum (List.map_congr_left fun p hp => by simp [htl p hp])

/-- Regrouping the pairs of degree sum above `D` by degree classes. -/
theorem degClass_regroup {D : ℕ} (hdeg : ∀ t < M, monoDeg d (mons t) ≤ D) (G : ℕ → ℕ → ℝ) :
    (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      if D < monoDeg d (mons i) + monoDeg d (mons j) then G i j else 0) =
    ∑ e₁ ∈ Finset.range (D + 1), ∑ e₂ ∈ Finset.range (D + 1), if D < e₁ + e₂ then
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        (if monoDeg d (mons i) = e₁ then (if monoDeg d (mons j) = e₂ then G i j else 0) else 0)
    else 0 := by
  classical
  have e : ∀ e₁ e₂, (if D < e₁ + e₂ then ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      (if monoDeg d (mons i) = e₁ then (if monoDeg d (mons j) = e₂ then G i j else 0) else 0)
      else 0) = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      (if monoDeg d (mons i) = e₁ then (if monoDeg d (mons j) = e₂ then
        (if D < e₁ + e₂ then G i j else 0) else 0) else 0) := by
    intro e₁ e₂
    split_ifs with h
    · rfl
    · simp
  simp_rw [e]
  set R := Finset.range (D + 1)
  set X : ℕ → ℕ → ℕ → ℕ → ℝ := fun i j e₁ e₂ =>
    if monoDeg d (mons i) = e₁ then (if monoDeg d (mons j) = e₂ then
      (if D < e₁ + e₂ then G i j else 0) else 0) else 0
  have hcol : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M,
      (if D < monoDeg d (mons i) + monoDeg d (mons j) then G i j else 0) =
        ∑ e₁ ∈ R, ∑ e₂ ∈ R, X i j e₁ e₂ := by
    intro i hi j hj
    have hi' : monoDeg d (mons i) ∈ R :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hdeg i (Finset.mem_range.mp hi)))
    have hj' : monoDeg d (mons j) ∈ R :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hdeg j (Finset.mem_range.mp hj)))
    rw [Finset.sum_eq_single (monoDeg d (mons i)) (fun b _ hb => Finset.sum_eq_zero fun c _ => by
        simp [X, Ne.symm hb]) (fun h => absurd hi' h)]
    rw [Finset.sum_eq_single (monoDeg d (mons j)) (fun c _ hc => by simp [X, Ne.symm hc])
      (fun h => absurd hj' h)]
    simp [X]
  calc (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
        if D < monoDeg d (mons i) + monoDeg d (mons j) then G i j else 0)
      = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ∑ e₁ ∈ R, ∑ e₂ ∈ R, X i j e₁ e₂ :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hcol i hi j hj
    _ = ∑ i ∈ Finset.range M, ∑ e₁ ∈ R, ∑ j ∈ Finset.range M, ∑ e₂ ∈ R, X i j e₁ e₂ :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ e₁ ∈ R, ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ∑ e₂ ∈ R, X i j e₁ e₂ :=
        Finset.sum_comm
    _ = ∑ e₁ ∈ R, ∑ i ∈ Finset.range M, ∑ e₂ ∈ R, ∑ j ∈ Finset.range M, X i j e₁ e₂ :=
        Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ e₁ ∈ R, ∑ e₂ ∈ R, ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, X i j e₁ e₂ :=
        Finset.sum_congr rfl fun e₁ _ => Finset.sum_comm

/-- **The truncation's per-mode bound** is the degree-class convolution sum (`partOk`). -/
theorem trunc_eq_degClass {D : ℕ} {pg : ℕ → List (ℕ × ℕ)} {tl : List (ℕ × ℕ)}
    (hpart : partOk M ((List.range M).flatMap pg ++ tl) = true) (hpg : pgOk d M mons pg = true)
    (hdeg : ∀ t < M, monoDeg d (mons t) ≤ D)
    (htl : ∀ p ∈ tl, D < monoDeg d (mons p.1) + monoDeg d (mons p.2)) {jb : JBook}
    {xA xB : ℕ → PC} (Bx : Finset (Fin n → ℤ)) (k : Fin n → ℤ) :
    (tl.map fun p => ∑ l ∈ Bx, ‖pinCoef (n := n) jb xA p.1 l‖ * ‖pinCoef jb xB p.2 (k - l)‖).sum =
      ∑ e₁ ∈ Finset.range (D + 1), ∑ e₂ ∈ Finset.range (D + 1), if D < e₁ + e₂ then
        mconv Bx (absDeg (d := d) jb M mons xA e₁) (absDeg (d := d) jb M mons xB e₂) k
      else 0 := by
  rw [tl_sum_eq hpart hpg hdeg htl (fun i j => ∑ l ∈ Bx, ‖pinCoef (n := n) jb xA i l‖ *
    ‖pinCoef jb xB j (k - l)‖), degClass_regroup hdeg]
  refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
  split_ifs with h
  · unfold mconv absDeg
    simp_rw [Finset.sum_mul_sum]
    symm
    rw [Finset.sum_comm (s := Bx)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := Bx)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : monoDeg d (mons i) = e₁ <;> by_cases hj : monoDeg d (mons j) = e₂ <;>
      simp [hi, hj]
  · rfl

/-- A list sum of finite sums is the finite sum of list sums. -/
theorem list_sum_finset_sum {β : Type*} (l : List β) (S : Finset (Fin n → ℤ))
    (a : β → (Fin n → ℤ) → ℂ) :
    (l.map fun p => ∑ k ∈ S, a p k).sum = ∑ k ∈ S, (l.map fun p => a p k).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem norm_list_sum_le {β : Type*} (l : List β) (f : β → ℂ) (g : β → ℝ)
    (h : ∀ p ∈ l, ‖f p‖ ≤ g p) : ‖(l.map f).sum‖ ≤ (l.map g).sum :=
  (norm_list_sum_map_le l f).trans (List.sum_le_sum fun p hp => h p hp)

theorem IsTrig.congr_left {F F' : (Fin n → ℂ) → ℂ} {S : Finset (Fin n → ℤ)}
    {c : (Fin n → ℤ) → ℂ} (h : IsTrig F S c) (hF : ∀ θ, F θ = F' θ) : IsTrig F' S c :=
  ⟨h.1, fun θ => (hF θ).symm.trans (h.2 θ)⟩

theorem IsTrig.congr_coef {F : (Fin n → ℂ) → ℂ} {S : Finset (Fin n → ℤ)}
    {c c' : (Fin n → ℤ) → ℂ} (h : IsTrig F S c) (hc : ∀ k, c k = c' k) : IsTrig F S c' :=
  ⟨fun k hk => (hc k).symm.trans (h.1 k hk), fun θ => by
    rw [h.2 θ]; exact Finset.sum_congr rfl fun k _ => by rw [hc k]⟩

/-- Finite sums. -/
theorem IsTrig.finsetSum {β : Type*} (s : Finset β) {F : β → (Fin n → ℂ) → ℂ}
    {S : Finset (Fin n → ℤ)} {c : β → (Fin n → ℤ) → ℂ} (h : ∀ p ∈ s, IsTrig (F p) S (c p)) :
    IsTrig (fun θ => ∑ p ∈ s, F p θ) S (fun k => ∑ p ∈ s, c p k) :=
  ⟨fun k hk => Finset.sum_eq_zero fun p hp => (h p hp).1 k hk, fun θ => by
    show ∑ p ∈ s, F p θ = _
    rw [Finset.sum_congr rfl fun p hp => (h p hp).2 θ, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]⟩

/-- **The product of pinned majorant models** (`mul_stmt` of v4). -/
theorem TFPinM.mul {jb : JBook} {D q : ℕ} {pg : ℕ → List (ℕ × ℕ)} {tl : List (ℕ × ℕ)}
    {Bx win Big : Finset (Fin n → ℤ)} {xA xB xC : ℕ → PC} {ρA ρB ρC : (Fin n → ℤ) → ℝ}
    {σA σB σC : ℝ} {f g : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hs : MulSpec (d := d) jb M mons D q pg tl Bx win Big xA xB xC ρA ρB ρC σA σB σC)
    (hf : TFPinM jb M mons xA q win ρA σA f) (hg : TFPinM jb M mons xB q win ρB σB g) :
    TFPinM jb M mons xC q win ρC σC (fun θ u => f θ u * g θ u) := by
  classical
  obtain ⟨hdeg, ⟨hpart, hpg, htl⟩, ⟨hSA, hSB, hSC⟩, ⟨hwA, hwB⟩, ⟨hBx, hBig⟩, hwin, htail⟩ := hs
  have hBA : ∀ k ∈ Bx, ∀ l ∈ win, k + l ∈ Big := fun k hk l hl =>
    hBig k (Finset.mem_union_left _ hk) l (Finset.mem_union_right _ hl)
  have hBB : ∀ k ∈ Bx, ∀ l ∈ Bx, k + l ∈ Big := fun k hk l hl =>
    hBig k (Finset.mem_union_left _ hk) l (Finset.mem_union_left _ hl)
  have hWW : ∀ k ∈ win, ∀ l ∈ win, k + l ∈ Big := fun k hk l hl =>
    hBig k (Finset.mem_union_right _ hk) l (Finset.mem_union_right _ hl)
  have hBxBig : Bx ⊆ Big := fun k hk => hBx (Finset.mem_union_left _ hk)
  have hwinBig : win ⊆ Big := fun k hk => hBx (Finset.mem_union_right _ hk)
  have hu : ∀ v ∈ realCell d, ru v ∈ polyDisc d 1 := fun v hv j => by
    simpa [ru, Complex.norm_real, Real.norm_eq_abs] using hv j
  set aA : (Fin n → ℤ) → ℝ := fun k => if k ∈ Bx then absAll jb M xA k else 0
  set aB : (Fin n → ℤ) → ℝ := fun k => if k ∈ Bx then absAll jb M xB k else 0
  -- the three products with remainders
  have h1 := FMaj.mul (win₃ := win) (Big := Big) (ρ₃ := fun k => mconv Bx aA ρB k)
    (σ₃ := (∑ k ∈ Big \ win, polyWt q k * mconv Bx aA ρB k) +
      (wl1 q Bx aA * σB + 0 * wl1 q win ρB + 0 * σB))
    (FMaj.ofPin (q := q) (mons := mons) (d := d) hSA) hg hwB hBA (fun _ _ => le_rfl) le_rfl
  have h2 := FMaj.mul (win₃ := win) (Big := Big) (ρ₃ := fun k => mconv Bx aB ρA k)
    (σ₃ := (∑ k ∈ Big \ win, polyWt q k * mconv Bx aB ρA k) +
      (wl1 q Bx aB * σA + 0 * wl1 q win ρA + 0 * σA))
    (FMaj.ofPin (q := q) (mons := mons) (d := d) hSB) hf hwA hBA (fun _ _ => le_rfl) le_rfl
  have h3 := FMaj.mul (win₃ := win) (Big := Big) (ρ₃ := fun k => mconv win ρA ρB k)
    (σ₃ := (∑ k ∈ Big \ win, polyWt q k * mconv win ρA ρB k) +
      (wl1 q win ρA * σB + σA * wl1 q win ρB + σA * σB))
    hf hg hwB hWW (fun _ _ => le_rfl) le_rfl
  -- the polynomial part: the pinning error and the truncated pairs
  have hmem : ∀ t < M, ∀ p ∈ pg t, p.1 < M ∧ p.2 < M := fun t ht p hp =>
    partOk_mem hpart (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, hp⟩))
  have hmemtl : ∀ p ∈ tl, p.1 < M ∧ p.2 < M := fun p hp =>
    partOk_mem hpart (List.mem_append_right _ hp)
  set cd : ℕ → (Fin n → ℤ) → ℂ := fun t k => ((pg t).map fun p : ℕ × ℕ =>
    cconv Bx (pinCoef jb xA p.1) (pinCoef jb xB p.2) k).sum - pinCoef jb xC t k
  set cc : ℕ × ℕ → (Fin n → ℤ) → ℂ := fun p k => cconv Bx (pinCoef jb xA p.1) (pinCoef jb xB p.2) k
  set mm : ℕ × ℕ → (Fin d → ℝ) → ℂ := fun p v =>
    monoVal (mons p.1) (ru v) * monoVal (mons p.2) (ru v)
  set C : (Fin n → ℤ) → (Fin d → ℝ) → ℂ := fun k v =>
    (∑ t ∈ Finset.range M, monoVal (mons t) (ru v) * cd t k) + (tl.map fun p => mm p v * cc p k).sum
  have hG : ∀ v : Fin d → ℝ, IsTrig (fun θ => pinPoly (d := d) n jb M mons xA θ (ru v) *
      pinPoly (d := d) n jb M mons xB θ (ru v) - pinPoly (d := d) n jb M mons xC θ (ru v)) Big
      (fun k => C k v) := by
    intro v
    have hT1 := IsTrig.finsetSum (Finset.range M) (S := Big) (fun t ht =>
      (((IsTrig.listSum (pg t) fun p hp => (isTrig_pinFun hSA (hmem t (Finset.mem_range.mp ht)
        p hp).1).mul (isTrig_pinFun hSB (hmem t (Finset.mem_range.mp ht) p hp).2) hBB).sub
        ((isTrig_pinFun hSC (Finset.mem_range.mp ht)).mono hBxBig)).const_mul
        (monoVal (mons t) (ru v))))
    have hT2 := IsTrig.listSum tl (S := Big) fun p hp =>
      ((isTrig_pinFun hSA (hmemtl p hp).1).mul (isTrig_pinFun hSB (hmemtl p hp).2) hBB).const_mul
        (mm p v)
    refine (hT1.add hT2).congr_left fun θ => ?_
    simp only [pinPoly]
    rw [show tfPoly M mons (fun k θ => pcFun jb.Lb n (xA k) θ / 2 ^ jb.P) θ (ru v) =
      tfPoly M mons (pinFun jb xA) θ (ru v) from rfl,
      show tfPoly M mons (fun k θ => pcFun jb.Lb n (xB k) θ / 2 ^ jb.P) θ (ru v) =
      tfPoly M mons (pinFun jb xB) θ (ru v) from rfl, tfPoly_mul_split hpart hpg]
    unfold tfPoly
    rw [show ∀ a b c : ℂ, a + b - c = (a - c) + b from fun a b c => by ring,
      ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      simp only [tfMulCoef, pinFun]
      ring
    · exact congrArg List.sum (List.map_congr_left fun p _ => by simp only [mm, pinFun]; ring)
  set β : (Fin n → ℤ) → ℝ := fun k =>
    (∑ t ∈ Finset.range M, ‖cd t k‖) + ∑ e₁ ∈ Finset.range (D + 1), ∑ e₂ ∈ Finset.range (D + 1),
      if D < e₁ + e₂ then
        mconv Bx (absDeg (d := d) jb M mons xA e₁) (absDeg (d := d) jb M mons xB e₂) k else 0
  have hCβ : ∀ k ∈ Big, ∀ v ∈ realCell d, ‖C k v‖ ≤ β k := by
    intro k _ v hv
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_monoVal_le_one (hu v hv) _)
    · rw [← trunc_eq_degClass hpart hpg hdeg htl Bx k]
      refine norm_list_sum_le tl _ _ fun p _ => ?_
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
      · rw [norm_mul]
        calc ‖monoVal (mons p.1) (ru v)‖ * ‖monoVal (mons p.2) (ru v)‖ ≤ 1 * 1 :=
              mul_le_mul (norm_monoVal_le_one (hu v hv) _) (norm_monoVal_le_one (hu v hv) _)
                (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [norm_mul]
  have h0 := FMaj.ofTrig (n := n) (d := d) (q := q) (win := win) (T := Big) (β := β)
    (F := fun θ u => pinPoly (d := d) n jb M mons xA θ u * pinPoly (d := d) n jb M mons xB θ u -
      pinPoly (d := d) n jb M mons xC θ u) C (fun t v _ => (hG v).2 (rθ t)) hCβ
  -- the sum of the four pieces, then the bounds
  have hsum := h0.add (h1.add (h2.add h3))
  refine (hsum.mono le_rfl (fun k hk => ?_) ?_).congr fun t v hv => ?_
  · have hkB : k ∈ Big := hwinBig hk
    have := hwin k hk
    simp only [mulPerMode] at this
    simp only [hkB, ↓reduceIte, mconv_ite_left, aA, aB]
    linarith
  · have htl' := htail
    simp only [mulPerMode, mul_add, Finset.sum_add_distrib] at htl'
    simp only [wl1_ite, mconv_ite_left, aA, aB, zero_mul, add_zero]
    have e : ∑ k ∈ Big \ win, polyWt q k * β k = (∑ k ∈ Big \ win, polyWt q k *
        ∑ e₁ ∈ Finset.range (D + 1), ∑ e₂ ∈ Finset.range (D + 1), if D < e₁ + e₂ then
          mconv Bx (absDeg (d := d) jb M mons xA e₁) (absDeg (d := d) jb M mons xB e₂) k
        else 0) + ∑ k ∈ Big \ win, polyWt q k * ∑ t ∈ Finset.range M, ‖cd t k‖ := by
      simp only [β, mul_add, Finset.sum_add_distrib]; ring
    rw [e]
    linarith
  · simp only
    ring

end KAM.CertificateSharp.PackedTF
