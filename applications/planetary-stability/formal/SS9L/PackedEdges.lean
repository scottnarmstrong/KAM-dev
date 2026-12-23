/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.PackedLink
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exact radial and tidal polynomial tests
-/

@[expose] public section
noncomputable section
namespace SS9.Wide.Piece
open Coeff Polynomial Bands

variable (p : Piece)

theorem radial_rep (i j : ℕ) :
    Rep large p.width (fine^8*solarDen^2) (p.radialError i j)
      ((square (p.dir i j))^3*(p.tidal i j).W^2-C (solarMass^2)) := by
  have s := p.sq_rep i j
  have w := p.w_rep i j
  have main := (((s.times s).times s).times (w.times w)).lift
    (by decide : 0 < solarDen^2)
  have c := Rep.constant large p.width (by decide : 0 < fine^8*solarDen^2)
    ((solarNum^2*fine^8:ℕ):ℤ)
  have eq : (((solarNum^2*fine^8:ℕ):ℤ):ℚ)/(fine^8*solarDen^2:ℕ) = solarMass^2 := by
    norm_num [solarMass,solarNum,solarDen,fine]
  rw [eq] at c
  rw [show (square (p.dir i j))^3 =
      square (p.dir i j)*square (p.dir i j)*square (p.dir i j) by ring,pow_two (p.tidal i j).W]
  exact main.minus c

theorem tide_rep (i j : ℕ) (a u : Fin 3) :
    Rep large p.width (fine^3) (p.tideError i j a u)
      (square (p.dir i j)*(p.tidal i j).J a u -
       num (p.dir i j) a u*(p.tidal i j).W) := by
  have z := (prep large p.pos_width coarse_pos (p.tide i j a u)).lift
    (by decide : 0 < (2:ℕ)^64)
  exact ((p.sq_rep i j).times z).minus ((p.num_rep i j a u).times (p.w_rep i j))

variable {p} {i j : ℕ}

theorem domain_bounds (ok : p.domain i j = true) :
    (if j = 9 then 75/1000 else 159/10000 : ℚ) ≤ lower p.width (square (p.dir i j)) ∧
    0 ≤ lower p.width (p.tidal i j).W ∧
    (((Bands.low (edge i j):ℚ)*2000+1)/(2*10^9))^2 ≤ lower p.width (square (p.dir i j)) ∧
    0 ≤ ((Bands.high (edge i j):ℚ)*2000-1)/(2*10^9) ∧
    size p.width (square (p.dir i j)) ≤ (((Bands.high (edge i j):ℚ)*2000-1)/(2*10^9))^2 := by
  simp only [domain,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨s,w⟩,wo⟩,lo⟩,bottom⟩,sign⟩,top⟩ := ok
  have u := p.sq_rep i j
  have sq := u.lower_eq p.pos_width s
  have size := (u.output p.pos_width s).1
  have W := (p.w_rep i j).lower_eq p.pos_width w
  have pos : (0:ℚ) < fine := by exact_mod_cast fine_pos
  have pos₂ := pow_pos pos 2
  rw [Nat.cast_mul,← pow_two] at sq size
  refine ⟨?_,?_,?_,?_,?_⟩
  · have L := Int.cast_le (R := ℚ) |>.mpr lo
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,sq] at L
    by_cases hj : j = 9 <;> simp only [hj,ite_true,ite_false,Int.cast_ofNat] at L ⊢
    all_goals apply le_of_mul_le_mul_right _ pos₂
    all_goals linarith only [L]
  · have V := Int.cast_le (R := ℚ) |>.mpr wo
    rw [W,Int.cast_zero] at V
    exact nonneg_of_mul_nonneg_left V pos
  · have L := Int.cast_le (R := ℚ) |>.mpr bottom
    simp only [Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_one,Int.cast_ofNat,
      Int.cast_natCast,sq] at L
    apply le_of_mul_le_mul_right _ pos₂
    linarith only [L]
  · have L := Int.cast_le (R := ℚ) |>.mpr sign
    push_cast at L
    exact div_nonneg L (by norm_num)
  · have L := Int.cast_le (R := ℚ) |>.mpr top
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_one,Int.cast_ofNat,
      Int.cast_natCast,size] at L
    apply le_of_mul_le_mul_right _ pos₂
    linarith only [L]

end SS9.Wide.Piece
end
end
