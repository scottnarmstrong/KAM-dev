/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47.PackedLink
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Assembly of the two force residuals at integer scale
-/

@[expose] public section
noncomputable section
namespace K47.Packed
open Coeff Polynomial

theorem weights_eq (i : Fin 4) :
    ((weight i:ℤ):ℚ)/denom = planetRatios i := by
  fin_cases i <;> norm_num [weight,denom,planetRatios]

theorem assemble_rep {b d : ℕ} {h : ℚ} (hd : 0 < d)
    {F : ℕ → ℕ → Word} {f : Orbit 3} {g : Fin 4 → Orbit 3} (i : Fin 4) (a : Fin 3)
    (star : ∀ j : Fin 4, Rep b h d (F j 4) (f j a))
    (pair : ∀ j : Fin 4, j ≠ i → Rep b h d (F i j) (g i j a)) :
    Rep b h (d*denom) (Packed.assemble F i) (weighted planetRatios f g i a) := by
  have solar := (star i).lift denom_pos
  have ind : Rep b h (d*denom) (Word.sum (fun j ↦ (F j 4).scale (weight j)) 4)
      (∑ j, C (planetRatios j)*f j a) := by
    apply Rep.sum (Nat.mul_pos hd denom_pos)
    intro j
    rw [← weights_eq]
    exact (star j).scale _ denom_pos
  have dir : Rep b h (d*denom)
      (Word.sum (fun j ↦ if j = i.val then .constant 0 else (F i j).scale (weight j)) 4)
      (∑ j : Fin 4, if j ≠ i then C (planetRatios j)*g i j a else 0) := by
    apply Rep.sum (Nat.mul_pos hd denom_pos)
    intro j
    by_cases ne : j = i
    · simp only [ne,ne_eq,not_true_eq_false,ite_false,ite_true]
      exact Rep.zero b h (Nat.mul_pos hd denom_pos)
    · rw [ite_eq_right (fun e ↦ ne (Fin.ext e)),ite_eq_left ne,← weights_eq]
      exact (pair j ne).scale _ denom_pos
  rw [← Finset.sum_filter] at dir
  have e : Finset.univ.filter (fun j : Fin 4 ↦ j ≠ i) = Finset.univ.erase i := by
    ext j
    simp
  rw [e] at dir
  have all := ((solar.plus ind).plus dir).neg
  unfold weighted
  rw [show -f i a - (∑ j, C (planetRatios j)*f j a) -
      ∑ j ∈ Finset.univ.erase i, C (planetRatios j)*g i j a =
      -(f i a + (∑ j, C (planetRatios j)*f j a) +
        ∑ j ∈ Finset.univ.erase i, C (planetRatios j)*g i j a) by abel]
  exact all

namespace Piece
variable (p : Piece)

theorem force_rep (i j : ℕ) (a : Fin 3) :
    Rep large p.width (fine*fine) (p.force i j a)
      (direct (p.tidal i j) (p.dir i j) a) :=
  (p.w_rep i j).times (p.dx_rep i j a)

theorem jacobian_rep (k i j : ℕ) (a : Fin 3) :
    Rep small p.width (coarse*coarse) (p.jacobian k i j a)
      (action (p.tidal i j) (p.mov k i j) a) := by
  apply Rep.sum (Nat.mul_pos coarse_pos coarse_pos)
  exact fun u ↦ (p.j_rep i j a u).times (p.dy_rep k i j u)

theorem acc_rep (i : Fin 4) (a : Fin 3) :
    Rep large p.width (fine*fine*denom) (p.accError i a)
      (p.segment.force planetRatios i a - second p.segment.q i a) := by
  apply Rep.minus
  · apply assemble_rep (Nat.mul_pos fine_pos fine_pos)
    · exact fun j ↦ p.force_rep j 4 a
    · intro j _
      have h := p.force_rep i j a
      rw [dir,ite_eq_right j.isLt.ne] at h
      exact h
  · exact (accel_prep large p.pos_width fine_pos p.reciprocal (p.pos i a)).lift
      (Nat.mul_pos fine_pos denom_pos)

theorem var_rep (k : Label 3) (i : Fin 4) (a : Fin 3) :
    Rep small p.width (coarse*coarse*denom) (p.varError (Join.address k) i a)
      (p.segment.tide planetRatios (p.segment.y k) i a - second (p.segment.y k) i a) := by
  apply Rep.minus
  · apply assemble_rep (Nat.mul_pos coarse_pos coarse_pos)
    · exact fun j ↦ p.jacobian_rep (Join.address k) j 4 a
    · intro j _
      have h := p.jacobian_rep (Join.address k) i j a
      rw [mov,ite_eq_right j.isLt.ne] at h
      exact h
  · exact (accel_prep small p.pos_width coarse_pos p.reciprocal
      (p.var (Join.address k) i a)).lift (Nat.mul_pos coarse_pos denom_pos)

end Piece
end K47.Packed
end
end
