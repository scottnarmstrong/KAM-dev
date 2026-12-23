/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47.PackedInput
public import K47.PackedWitness
public import K47.JoinRows
public import K47.LogOrbit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Interpreting the integers as a step of the rational trace
-/
@[expose] public section
noncomputable section
namespace K47.Packed
open Polynomial Coeff

namespace Rep
variable {b n d : ℕ} {h : ℚ} {x : Word} {p : Poly}

theorem sum (hd : 0 < d) {f : ℕ → Word} {g : Fin n → Poly}
    (ok : ∀ i, Rep b h d (f i.val) (g i)) :
    Rep b h d (.sum f n) (∑ i, g i) := by
  induction n with
  | zero =>
    rw [Word.sum,Fin.sum_univ_zero]
    exact zero b h hd
  | succ n ih =>
    rw [Word.sum,Fin.sum_univ_castSucc]
    exact (ih (g := fun j ↦ g j.castSucc) (fun j ↦ ok j.castSucc)).plus (ok (Fin.last n))

theorem check {m k : ℕ} (rep : Rep b h d x p) (hh : 0 < h) (hk : 0 < k)
    (test : x.le b d m k = true) : size h p ≤ (m:ℚ)/k := by
  simp only [Word.le,Bool.and_eq_true,decide_eq_true_eq] at test
  have data : (x.size b:ℚ) * k ≤ m*d := by exact_mod_cast test.2
  rw [(rep.output hh test.1).1,mul_right_comm] at data
  exact (le_div_iff₀ (by exact_mod_cast hk : (0:ℚ) < k)).mpr
    (le_of_mul_le_mul_right data (by exact_mod_cast rep.positive : (0:ℚ) < d))

end Rep

theorem fine_pos : 0 < fine := by decide
theorem coarse_pos : 0 < coarse := by decide
theorem denom_pos : 0 < denom := by decide

def Node.point (v : Node) : Point 3 := fun i ↦ (v.state (Join.address i) : ℚ) / fine

def Node.corner (v : Node) : Corner 3 :=
  ⟨v.point,Join.square v.frame,Join.square v.inverse,6/10^8⟩

namespace Piece
variable (p : Piece)

def width : ℚ := 1/p.inv
def q (i : ℕ) : Line 3 := fun a ↦ poly p.width fine (p.pos i a)
def y (k i : ℕ) : Line 3 := fun a ↦ poly p.width coarse (p.var k i a)
def dir (i j : ℕ) : Line 3 := if j = 4 then p.q i else p.q i - p.q j
def mov (k i j : ℕ) : Line 3 := if j = 4 then p.y k i else p.y k i - p.y k j
def tidal (i j : ℕ) : Tidal :=
  ⟨poly p.width fine (unpack (2^175) 67 (p.radial (edge i j))),
    fun a u ↦ poly p.width coarse (p.tide i j a u)⟩

def segment : Segment where
  q i := p.q i
  y k i := p.y (Join.address k) i
  solar i := p.tidal i 4
  pair i j := p.tidal i j

theorem width_ok : 1/8 ≤ p.width ∧ p.width ≤ 1/4 := by
  unfold width inv
  split <;> norm_num

theorem pos_width : 0 < p.width := lt_of_lt_of_le (by norm_num) p.width_ok.1

theorem reciprocal : p.width⁻¹ = (p.inv:ℚ) := by simp [width]

theorem x_rep (i : ℕ) (a : Fin 3) : Rep large p.width fine (p.X i a) (p.q i a) :=
  prep _ p.pos_width fine_pos _

theorem y_rep (k i : ℕ) (a : Fin 3) :
    Rep small p.width coarse (p.Y k i a) (p.y k i a) :=
  prep _ p.pos_width coarse_pos _

theorem w_rep (i j : ℕ) :
    Rep large p.width fine (p.W i j) (p.tidal i j).W :=
  prep _ p.pos_width fine_pos _

theorem j_rep (i j : ℕ) (a u : Fin 3) :
    Rep small p.width coarse (p.J i j a u) ((p.tidal i j).J a u) :=
  prep _ p.pos_width coarse_pos _

theorem dx_rep (i j : ℕ) (a : Fin 3) :
    Rep large p.width fine (p.dx i j a) (p.dir i j a) := by
  unfold dx dir
  split
  · exact p.x_rep i a
  · exact (p.x_rep i a).minus (p.x_rep j a)

theorem dy_rep (k i j : ℕ) (a : Fin 3) :
    Rep small p.width coarse (p.dy k i j a) (p.mov k i j a) := by
  unfold dy mov
  split
  · exact p.y_rep k i a
  · exact (p.y_rep k i a).minus (p.y_rep k j a)

theorem sq_rep (i j : ℕ) :
    Rep large p.width (fine*fine) (p.sq i j) (square (p.dir i j)) := by
  apply Rep.sum (Nat.mul_pos fine_pos fine_pos)
  intro a
  rw [pow_two]
  exact (p.dx_rep i j a).times (p.dx_rep i j a)

theorem num_rep (i j : ℕ) (a u : Fin 3) :
    Rep large p.width (fine*fine)
      ((if a.val = u.val then p.sq i j else Word.constant 0).minus
        (((p.dx i j a).times (p.dx i j u)).scale 3))
      (num (p.dir i j) a u) := by
  unfold num
  apply Rep.minus
  · simp only [← Fin.ext_iff]
    split
    · exact p.sq_rep i j
    · exact Rep.zero _ _ (Nat.mul_pos fine_pos fine_pos)
  · have H := ((p.dx_rep i j a).times (p.dx_rep i j u)).multInt 3
    rw [mul_assoc]
    simpa only [Int.cast_ofNat,map_ofNat] using H

end Piece
end K47.Packed
end
end
