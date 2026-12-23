/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Jet
public import K47N.DigitsProof
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Recovering the original radial test from its differentiated form
-/

public section
noncomputable section
namespace K47N.Narrow
set_option exponentiation.threshold 2048
open K47.Packed K47.Coeff Polynomial

theorem digits : 2^(2*288-1:ℕ) = (radix:ℕ) := by
  unfold radix
  rw [show 2*288-1 = (575:ℕ) by decide]

theorem narrow : radix ≤ large := by
  unfold radix large
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)

theorem readout {b : ℕ} {u : Word} {f : Poly} (a : Rep b 1 1 u f)
    (test : u.bound < b) :
    (u.size b:ℚ) = size 1 f ∧ (low b u.code:ℚ) = f.eval 0 := by
  simpa only [Nat.cast_one,mul_one] using a.output one_pos test

variable {s w ds dw u v : Word}

theorem error0 {f g : Poly} (a : Rep radix 1 1 s f) (b : Rep radix 1 1 w g)
    (hs : s.bound < radix) (hw : w.bound < radix) :
    (initialError s w:ℚ) = |Jet.factor * (f.eval 0^3 * g.eval 0^2) - Jet.offset| := by
  rw [initialError,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Jet.factor,Jet.offset,
    (readout a hs).2,(readout b hw).2]
  rw [mul_comm _ ((solarDen:ℚ)^2)]

theorem growth (a : Same radix large s u) (b : Same radix large w v) :
    (Shared.radial (blank s) (blank w)).bound = (Shared.radial u v).bound := by
  simp only [Shared.radial,blank,Word.times,Word.scale,Word.minus,Word.plus,Word.neg,
    a.length,b.length,a.bound,b.bound]

theorem radial_bound (a : Jet s ds u) (b : Jet w dw v)
    (hs : s.bound < radix) (hw : w.bound < radix)
    (hr : (Shared.radial u v).bound < large) (hd : (slope s w ds dw).bound < radix) :
    (Shared.radial u v).size large ≤ initialError s w +
      (s.size radix)^2 * w.size radix * (slope s w ds dw).size radix * solarDen^2 := by
  obtain ⟨f,ra,rb,dr⟩ := a.formula
  obtain ⟨g,ta,tb,dt⟩ := b.formula
  have main := (readout (Jet.radial_rep rb tb) hr).1
  have deriv := (readout (Jet.slope_rep ra ta dr dt) hd).1
  apply (Nat.cast_le (α := ℚ)).mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,main,deriv,
    (readout ra hs).1,(readout ta hw).1,error0 ra ta hs hw]
  have H := Variation.bound f g Jet.factor Jet.offset
  rw [abs_of_nonneg (show 0 ≤ Jet.factor by unfold Jet.factor;positivity)] at H
  exact H

theorem radial_sound (a : Jet s ds u) (b : Jet w dw v)
    (hs : s.bound < radix) (hw : w.bound < radix) {m n : ℕ}
    (h : radialCheck s w ds dw m n = true) :
    (Shared.radial u v).le large (fine^8*solarDen^2) m n = true := by
  simp only [radialCheck,Bool.and_eq_true,decide_eq_true_eq,growth a.same b.same,
    Digits.size_eq (by decide : 0 < 288),digits] at h
  simp only [Word.le,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨h.1.1,(Nat.mul_le_mul_right n (radial_bound a b hs hw h.1.1 h.1.2)).trans h.2⟩

theorem distances_sound (a : Same radix large s u) (b : Same radix large w v)
    {k j : ℕ} (h : distances k j s w = true) :
    Shared.distances k j u v = true ∧ s.bound < radix ∧ w.bound < radix ∧
      1 + (Digits.lower 288 s).toNat / fine^2 = Piece.allowance u := by
  simp only [distances,Bool.and_eq_true,decide_eq_true_eq,
    Digits.size_eq (by decide : 0 < 288),Digits.lower_eq (by decide : 0 < 288),digits] at h
  have hs := h.1.1.1.1.1.1
  have hw := h.1.1.1.1.1.2
  refine ⟨?_,hs,hw,?_⟩
  · simp only [Shared.distances,Bool.and_eq_true,decide_eq_true_eq]
    rw [a.size narrow hs,a.lo narrow hs,b.lower narrow hw] at h
    exact ⟨⟨⟨⟨⟨⟨a.safe narrow hs,b.safe narrow hw⟩,h.1.1.1.1.2⟩,h.1.1.1.2⟩,
      h.1.1.2⟩,h.1.2⟩,h.2⟩
  · rw [Digits.lower_eq (by decide : 0 < 288),digits,a.lower narrow hs,Piece.allowance]

end K47N.Narrow
end
end
