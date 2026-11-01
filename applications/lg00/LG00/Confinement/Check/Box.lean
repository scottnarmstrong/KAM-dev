/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Confinement.Bridge
public import KAM.Certificate.Sound.Ham

/-!
# LG00-CONF: the derivative bounds on the action box (CF2, CF3)

The disc pass of a certificate's Hamiltonian jet (`Slp.balls`, the pass of `checkHamBounds`) run on
a polydisc `D_B = certDomain 2 ρ_B centre_B radius_B` over the action box `[α, β]`:

* `boxSlotsOk J bs m M`: the slot balls of `∂H/∂a₂` and `∂H/∂a₁` (`d1` slots `phaseNat (inr 1) = 3`
  and `phaseNat (inr 0) = 2`) satisfy `Re + r ≤ −m` and `|re| + |im| + r ≤ M`;
* `checkBoxDeriv c B`: the weight of `D_B`, the real box strictly inside the polydisc, the disc pass
  succeeds and `boxSlotsOk` (the pass is the expensive part; `checkBoxDeriv_of_balls` takes it as an
  equation `… = some bs`, so it can be proved in chunks as for `checkHamBounds`);
* `checkBoxDeriv_sound`: CF2 and CF3 for `lg00Hc` on `ℝ² × [α, β]`, for a certificate with
  `IsLG00Ham c.H` (`der₂_of_complex`, `der₁_of_complex`).
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM.Application.Confinement

open KAM KAM.Certificate KAM.Application CertArith

variable {α : Type}

/-- The action box `[α, β]` and the polydisc over it for the disc pass (emitted data). -/
structure BoxData where
  boxLo : Fin 2 → ℚ
  boxHi : Fin 2 → ℚ
  m : ℚ
  M : ℚ
  weight : CertWeight
  centre : List ℚ
  radius : List ℚ

/-- The slot conditions of CF2, CF3 on the balls of a disc pass. -/
def boxSlotsOk (J : HamJet) (bs : List (CC ℚ × ℚ)) (m M : ℚ) : Bool :=
  decide ((bs.getD (J.d1.getD 3 0) ballZero).1.re + (bs.getD (J.d1.getD 3 0) ballZero).2 ≤ -m) &&
    decide (ballMagQ (bs.getD (J.d1.getD 2 0) ballZero) ≤ M) &&
    decide (J.d1.getD 3 0 < bs.length) && decide (J.d1.getD 2 0 < bs.length)

/-- The box lies strictly inside the polydisc, which has a valid weight (so a positive strip
width). -/
def boxInPolydisc (c : TorusCertificate 2 α) (B : BoxData) : Bool :=
  checkWeight B.weight c.expHalvings c.expOrder &&
    decide (∀ j : Fin 2, B.centre.getD j 0 - B.radius.getD j 0 < B.boxLo j ∧
      B.boxHi j < B.centre.getD j 0 + B.radius.getD j 0)

/-- **CF2, CF3 as one check**: the box in the polydisc, the disc pass on it, the slot bounds. -/
def checkBoxDeriv (c : TorusCertificate 2 α) (B : BoxData) : Bool :=
  boxInPolydisc c B &&
    match c.ham.jet.prog.balls 2 B.weight B.centre B.radius c.expOrder with
    | some bs => boxSlotsOk c.ham.jet bs B.m B.M
    | none => false

theorem checkBoxDeriv_of_balls {c : TorusCertificate 2 α} {B : BoxData}
    {bs : List (CC ℚ × ℚ)}
    (hb : c.ham.jet.prog.balls 2 B.weight B.centre B.radius c.expOrder = some bs)
    (hin : boxInPolydisc c B = true) (hok : boxSlotsOk c.ham.jet bs B.m B.M = true) :
    checkBoxDeriv c B = true := by
  simp [checkBoxDeriv, hb, hin, hok]

/-- The polydisc of the box. -/
def boxDomain (B : BoxData) : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ)) :=
  certDomain 2 B.weight.rho B.centre B.radius

theorem realInclusion₂_mem_boxDomain {c : TorusCertificate 2 α} {B : BoxData}
    (hin : boxInPolydisc c B = true) {p : Phase}
    (hp : p ∈ boxSet (fun j => (B.boxLo j : ℝ)) fun j => (B.boxHi j : ℝ)) :
    realInclusion₂ 2 p ∈ boxDomain B := by
  simp only [boxInPolydisc, Bool.and_eq_true, decide_eq_true_eq] at hin
  obtain ⟨hW, hbox⟩ := hin
  refine ⟨fun i => ?_, fun j => ?_⟩
  · simpa using CertWeight.rho_pos hW
  · obtain ⟨h1, h2⟩ := hbox j
    have h1' : ((B.centre.getD j 0 : ℚ) : ℝ) - B.radius.getD j 0 < B.boxLo j := by
      exact_mod_cast h1
    have h2' : (B.boxHi j : ℝ) < ((B.centre.getD j 0 : ℚ) : ℝ) + B.radius.getD j 0 := by
      exact_mod_cast h2
    have hl := hp.1 j
    have hh := hp.2 j
    simp only at hl hh
    have e : (realInclusion₂ 2 p).2 j - (((B.centre.getD j.val 0 : ℚ) : ℝ) : ℂ) =
        ((p.2 j - (B.centre.getD j.val 0 : ℚ) : ℝ) : ℂ) := by simp
    have : ‖(realInclusion₂ 2 p).2 j - ((B.centre.getD j.val 0 : ℚ) : ℂ)‖ =
        |p.2 j - (B.centre.getD j.val 0 : ℚ)| := by
      rw [show ((B.centre.getD j.val 0 : ℚ) : ℂ) = (((B.centre.getD j.val 0 : ℚ) : ℝ) : ℂ) by
        push_cast; rfl, e, Complex.norm_real, Real.norm_eq_abs]
    rw [this, abs_lt]
    constructor <;> linarith

/-- `c.H` is holomorphic and real on the polydisc of the box (certified denominators). -/
theorem isRealHolo_boxDomain {c : TorusCertificate 2 α} {B : BoxData} {bs : List (CC ℚ × ℚ)}
    (hW : checkWeight B.weight c.expHalvings c.expOrder = true)
    (hb : c.ham.jet.prog.balls 2 B.weight B.centre B.radius c.expOrder = some bs) :
    IsRealHolo (boxDomain B) c.H := by
  have hnv := c.ham.nonvanishingOn_of_balls hW hb
  exact ⟨isOpen_certDomain _ _ _ _,
    (c.ham.contDiffOn_eval (isOpen_certDomain _ _ _ _) hnv).differentiableOn (by simp),
    fun y _ => c.ham.eval_real y.1 y.2⟩

/-- **Soundness of the box check**: CF2 and CF3 for `lg00Hc` on `ℝ² × [α, β]`. -/
theorem checkBoxDeriv_sound {c : TorusCertificate 2 α} (hid : IsLG00Ham c.H) {B : BoxData}
    (h : checkBoxDeriv c B = true)
    (hpos : ∀ j, 0 < (lg00Ic j : ℝ) + (lg00Ell : ℝ) * (B.boxLo j : ℝ)) :
    (∀ p : Phase, p.2 ∈ Set.Icc (fun j => (B.boxLo j : ℝ)) (fun j => (B.boxHi j : ℝ)) →
      fderiv ℝ lg00Hc p ((0 : Fin 2 → ℝ), Pi.single 1 1) ≤ -(B.m : ℝ)) ∧
    (∀ p : Phase, p.2 ∈ Set.Icc (fun j => (B.boxLo j : ℝ)) (fun j => (B.boxHi j : ℝ)) →
      |fderiv ℝ lg00Hc p ((0 : Fin 2 → ℝ), Pi.single 0 1)| ≤ (B.M : ℝ)) := by
  unfold checkBoxDeriv at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hin, hrest⟩ := h
  cases hb : c.ham.jet.prog.balls 2 B.weight B.centre B.radius c.expOrder with
  | none => rw [hb] at hrest; exact absurd hrest (by simp)
  | some bs =>
  rw [hb] at hrest
  simp only [boxSlotsOk, Bool.and_eq_true, decide_eq_true_eq] at hrest
  obtain ⟨⟨⟨h2, h1⟩, hl2⟩, hl1⟩ := hrest
  have hW : checkWeight B.weight c.expHalvings c.expOrder = true := by
    simp only [boxInPolydisc, Bool.and_eq_true] at hin; exact hin.1
  have hD := isRealHolo_boxDomain hW hb
  have hnv := c.ham.nonvanishingOn_of_balls hW hb
  have hsub : ∀ p ∈ boxSet (fun j => (B.boxLo j : ℝ)) (fun j => (B.boxHi j : ℝ)),
      realInclusion₂ 2 p ∈ boxDomain B := fun p hp => realInclusion₂_mem_boxDomain hin hp
  -- the slot of `∂H/∂a_j` at a point of the polydisc
  have hslot (j : Fin 2) {z : (Fin 2 → ℂ) × (Fin 2 → ℂ)} (hz : z ∈ boxDomain B)
      (hj : c.ham.jet.d1.getD (phaseNat (Sum.inr j : Fin 2 ⊕ Fin 2)) 0 < bs.length) :
      ‖fderiv ℂ c.H z ((0 : Fin 2 → ℂ), Pi.single j 1) -
        (bs.getD (c.ham.jet.d1.getD (phaseNat (Sum.inr j : Fin 2 ⊕ Fin 2)) 0) ballZero).1.toC‖ ≤
        (bs.getD (c.ham.jet.d1.getD (phaseNat (Sum.inr j : Fin 2 ⊕ Fin 2)) 0) ballZero).2 := by
    have hv := Slp.val_mem_ball c.ham.jet.prog hW hb hz _ hj
    rw [c.ham.jet_d1 (isOpen_certDomain _ _ _ _) hnv hz (Sum.inr j), phaseBasis_inr] at hv
    exact hv
  refine ⟨der₂_of_complex hid hD hpos hsub fun z hz => ?_,
    der₁_of_complex hid hD hpos hsub fun z hz => ?_⟩
  · have hs := hslot 1 hz hl2
    have hre := (Complex.re_le_norm _).trans hs
    simp only [Complex.sub_re] at hre
    have e : (bs.getD (c.ham.jet.d1.getD 3 0) ballZero).1.toC.re =
        ((bs.getD (c.ham.jet.d1.getD 3 0) ballZero).1.re : ℝ) := rfl
    change (fderiv ℂ c.H z ((0 : Fin 2 → ℂ), Pi.single 1 1)).re ≤ -(B.m : ℝ)
    have h2' : (((bs.getD (c.ham.jet.d1.getD 3 0) ballZero).1.re +
        (bs.getD (c.ham.jet.d1.getD 3 0) ballZero).2 : ℚ) : ℝ) ≤ ((-B.m : ℚ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h2'
    have hre' : (fderiv ℂ c.H z ((0 : Fin 2 → ℂ), Pi.single 1 1)).re -
        (bs.getD (c.ham.jet.d1.getD 3 0) ballZero).1.toC.re ≤
        ((bs.getD (c.ham.jet.d1.getD 3 0) ballZero).2 : ℝ) := hre
    rw [e] at hre'
    linarith
  · have hs := hslot 0 hz hl1
    have hm := norm_le_ballMagQ_of_mem hs
    have h1' : (ballMagQ (bs.getD (c.ham.jet.d1.getD 2 0) ballZero) : ℝ) ≤ (B.M : ℝ) := by
      exact_mod_cast h1
    exact hm.trans h1'

end LG00.Confinement
