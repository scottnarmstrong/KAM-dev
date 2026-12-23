/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Narrow
public import K47N.Repack
public import K47N.Variation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The independent variable and its derivative at both bases
-/

@[expose] public section
noncomputable section
namespace K47N.Narrow
open K47.Packed K47.Coeff Polynomial

structure Jet (x d u : Word) : Prop where
  same : Same radix large x u
  formula : ∃ f : Poly, Rep radix 1 1 x f ∧ Rep large 1 1 u f ∧ Rep radix 1 1 d (derivative f)

namespace Jet
variable {x d u y e v : Word}

theorem raw (l : List ℤ) :
    Jet (.prep radix l) (.prep radix (deriv 1 l)) (.prep large l) := by
  refine ⟨Same.raw ..,_,prep radix one_pos one_pos l,prep large one_pos one_pos l,?_⟩
  rw [derivative_poly (j := 1) (by simp)]
  exact prep _ one_pos one_pos _

theorem minus (a : Jet x d u) (b : Jet y e v) :
    Jet (x.minus y) (d.minus e) (u.minus v) := by
  obtain ⟨f,r,s,t⟩ := a.formula
  obtain ⟨g,i,j,k⟩ := b.formula
  refine ⟨a.same.minus b.same,f-g,r.minus i,s.minus j,?_⟩
  rw [map_sub]
  exact t.minus k

theorem position (p : Piece) (i j a : ℕ) :
    Jet (Shared.dx (X p) i j a) (Shared.dx (X' p) i j a) (p.dx i j a) := by
  unfold Shared.dx Piece.dx
  split
  · exact raw _
  · exact (raw _).minus (raw _)

theorem weight (p : Piece) (i j : ℕ) : Jet (W p i j) (W' p i j) (p.W i j) :=
  raw _

theorem sum_squares {a d b : ℕ → Word} (r : ∀ i, Jet (a i) (d i) (b i)) (n : ℕ) :
    Jet (Word.sum (fun i ↦ (a i).times (a i)) n)
      ((Word.sum (fun i ↦ (a i).times (d i)) n).scale 2)
      (Word.sum (fun i ↦ (b i).times (b i)) n) := by
  refine ⟨Same.sum (fun i ↦ (r i).same.times (r i).same) n,?_⟩
  suffices ∃ f : Poly, Rep radix 1 1 (Word.sum (fun i ↦ (a i).times (a i)) n) f ∧
      Rep large 1 1 (Word.sum (fun i ↦ (b i).times (b i)) n) f ∧
      ∃ g : Poly, Rep radix 1 1 (Word.sum (fun i ↦ (a i).times (d i)) n) g ∧
        derivative f = C (2:ℚ)*g by
    obtain ⟨f,h,j,g,k,e⟩ := this
    refine ⟨f,h,j,?_⟩
    rw [e]
    simpa only [Int.cast_ofNat] using k.multInt 2
  induction n with
  | zero =>
    simp only [Word.sum]
    exact ⟨0,Rep.zero _ _ one_pos,Rep.zero _ _ one_pos,0,Rep.zero _ _ one_pos,by simp⟩
  | succ n ih =>
    obtain ⟨f,h,j,g,k,e⟩ := ih
    obtain ⟨p,z,y,t⟩ := (r n).formula
    refine ⟨f+p*p,h.plus (z.times z),j.plus (y.times y),g+p*derivative p,
      k.plus (z.times t),?_⟩
    rw [map_add,derivative_mul,e,map_ofNat]
    ring

theorem square {a d b : ℕ → Word} (r : ∀ i, Jet (a i) (d i) (b i)) :
    Jet (sq a) (dsq a d) (sq b) := sum_squares r 3

theorem slope_rep {s w ds dw : Word} {f g : Poly} (a : Rep radix 1 1 s f)
    (b : Rep radix 1 1 w g) (c : Rep radix 1 1 ds (derivative f))
    (d : Rep radix 1 1 dw (derivative g)) :
    Rep radix 1 1 (slope s w ds dw) (Variation.slope f g) := by
  simpa only [slope,Variation.slope,Int.cast_ofNat,Nat.one_mul] using
    (((c.times b).multInt 3).plus ((a.times d).multInt 2))

def factor : ℚ := (solarDen:ℚ)^2
def offset : ℚ := (solarNum:ℚ)^2 * (fine:ℚ)^8

theorem radial_rep {u v : Word} {f g : Poly} (a : Rep large 1 1 u f)
    (b : Rep large 1 1 v g) :
    Rep large 1 1 (Shared.radial u v) (Variation.residual f g factor offset) := by
  have K := ((((a.times a).times a).times (b.times b)).multInt (solarDen^2 : ℕ)).minus
    (Rep.constant large 1 (d := 1) one_pos (solarNum^2*fine^8 : ℕ))
  simp only [Int.cast_natCast,Nat.cast_one,div_one,mul_one] at K
  rw [Variation.residual,pow_succ f 2,pow_two f,pow_two g,factor,offset,
    ← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul]
  exact K

end Jet
end K47N.Narrow
end
end
