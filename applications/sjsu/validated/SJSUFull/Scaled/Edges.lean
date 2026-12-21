/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Scaled.Substitute
public import SJSUFull.Rational.RationalField
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Preservation of all rational tests for the six edges. The radial differential
identity has exactly one derivative. Its size must therefore be divided by two.
-/

public section
noncomputable section
namespace SJSUScaled
open Polynomial SJSURational

variable {d : ℕ} {a : Limits} {m L : ℚ}

@[expose] def line (x : Line d) : Line d := fun i => halve (x i)
@[expose] def aux (b : Auxiliary d) : Auxiliary d :=
  ⟨halve b.S,halve b.W,fun i j => halve (b.J i j)⟩
@[expose] def allAux (b : Auxiliaries d) : Auxiliaries d :=
  ⟨fun i => aux (b.sun i),fun i j => aux (b.pair i j)⟩
@[expose] def orbit (x : Orbit d) : Orbit d := fun i => line (x i)
@[expose] def diff (s : Poly) := eighth (s-C (s.eval 0))

structure Edge (a : Limits) (m L : ℚ) (x : Line d) (b : Auxiliary d) : Prop where
  lower : L ≤ b.S.eval 0 - diff b.S
  upper : b.S.eval 0 + diff b.S ≤ 1536
  close : eighth (b.S - square x) ≤ a.square
  positive : 0 ≤ b.W.eval 0
  initial : |(b.S.eval 0)^3*(b.W.eval 0)^2-m^2| + 81*a.mass ≤ a.initial
  residual : 1/2*eighth (2*b.S*derivative b.W + 3*derivative b.S*b.W) ≤ a.differential
  matrix : ∀ i, ∑ j, eighth (jacError x b i j) ≤ a.jacobian

theorem square_line (x : Line d) : square (line x) = halve (square x) := by
  simp only [square,line,map_sum,map_pow]

theorem diff_size (s : Poly) : excursion (halve s) = diff s := by
  rw [excursion,halve_eval,zero_div,← halve_C (s.eval 0),← map_sub,halve_size]
  rfl

theorem radial_size (s w : Poly) :
    size (2*halve s*derivative (halve w) + 3*derivative (halve s)*halve w) =
      1/2*eighth (2*s*derivative w + 3*derivative s*w) := by
  rw [← weight _ (by norm_num : (0:ℚ)<1/2)]
  congr 1
  simp only [halve_d,map_add,map_mul,map_ofNat]
  ring

theorem jac_size (x : Line d) (b : Auxiliary d) (i j : Fin d) :
    size (jacError (line x) (aux b) i j) = eighth (jacError x b i j) := by
  rw [← halve_size]
  congr 1
  unfold jacError
  rw [square_line]
  split <;> simp only [aux,line,map_mul,map_sub,map_ofNat,map_zero]

theorem Edge.sound {x : Line d} {b : Auxiliary d} (h : Edge a m L x b) :
    EdgeCheck a m L (line x) (aux b) := by
  constructor
  · constructor
    · simpa only [aux,halve_eval,zero_div,diff_size] using h.lower
    · simpa only [aux,halve_eval,zero_div,diff_size] using h.upper
    · change size (halve b.S - square (line x)) ≤ _
      rw [square_line,← map_sub,halve_size]
      exact h.close
    · simpa only [aux,halve_eval,zero_div] using h.positive
    · simpa only [aux,halve_eval,zero_div] using h.initial
    · simpa only [aux,radial_size] using h.residual
  intro i
  simp only [jac_size]
  exact h.matrix i

structure Edges (a : Limits) (m : ℚ) (q : Orbit d) (b : Auxiliaries d) : Prop where
  star : ∀ i, Edge a m (121/6) (q i) (b.sun i)
  pair : ∀ i j, i ≠ j → Edge a m 5 (q i-q j) (b.pair i j)

theorem Edges.sound {x : Orbit d} {b : Auxiliaries d} (h : Edges a m x b) :
    EdgeChecks a m (orbit x) (allAux b) := by
  refine ⟨fun i => (h.star i).sound,?_⟩
  intro i j ne
  have he : orbit x i - orbit x j = line (x i - x j) := by
    funext k
    simp only [orbit,line,Pi.sub_apply,map_sub]
  rw [he]
  exact (h.pair i j ne).sound

end SJSUScaled
end
