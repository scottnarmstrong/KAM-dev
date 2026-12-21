/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Scaled.Edges
public import SJSUFull.Rational.RationalPath
import Mathlib.Tactic.NormNum

/-!
The proposed position and variation have second derivatives in the short
time variable. Divide their defects by four to recover the physical tests.
The force and all columns are assembled in the moving-Sun equations.
-/

public section
noncomputable section
namespace SJSUScaled
open Polynomial SJSURational

variable {d : ℕ} {a : Limits} {c : Ratios} {m r : ℚ}

theorem acceleration (f x : Poly) :
    size (halve f - derivative (derivative (halve x))) =
      1/4*eighth (4*f - derivative (derivative x)) := by
  rw [halve_dd,← weight _ (by norm_num : (0:ℚ)<1/4)]
  congr 1
  have hc : C (1/4:ℚ)*(4:Poly) = 1 := by
    rw [← map_ofNat C 4,← map_mul]
    norm_num
  rw [map_sub,map_mul,map_ofNat,mul_sub,← mul_assoc,hc,one_mul]

theorem force (b : Auxiliaries d) (x : Orbit d) :
    build c (allAux b) (orbit x) mulW = orbit (build c b x mulW) := by
  funext i j
  simp only [build,mulW,allAux,aux,orbit,line,Pi.sub_apply,map_sub,map_sum,
    map_mul,map_neg,halve_C]

theorem tangent (b : Auxiliaries d) (x : Orbit d) :
    build c (allAux b) (orbit x) mulJ = orbit (build c b x mulJ) := by
  funext i j
  simp only [build,mulJ,allAux,aux,orbit,line,Pi.sub_apply,map_sub,map_sum,
    map_mul,map_neg,halve_C]

@[expose] def physical (b : Local d) : Local d :=
  ⟨orbit b.q,fun j => orbit (b.y j),allAux b.edges,b.columnLimit⟩

@[expose] def bound (f x : Orbit d) (r : ℚ) : Prop :=
  ∀ i j, 1/4*eighth (4*f i j - derivative (derivative (x i j))) ≤ r

theorem bound.sound {f x : Orbit d} (h : bound f x r) :
    channel (orbit f - speed (speed (orbit x))) r := by
  intro i j
  simp only [Pi.sub_apply,orbit,line,speed,acceleration]
  exact h i j

structure Tests (a : Limits) (m : ℚ) (c : Ratios) (b : Local d) : Prop where
  edges : Edges a m b.q b.edges
  center : bound (build c b.edges b.q mulW) b.q a.center
  position : ∀ i j k, eighth (b.y i j k) ≤ 11
  variation : ∀ i, bound (build c b.edges (b.y i) mulJ) (b.y i) b.columnLimit
  sizePosition : (6*d:ℚ)*11 ≤ a.position
  sizeFrame : (6*d:ℚ)*b.columnLimit ≤ a.frame
  nonnegative : 0 ≤ b.columnLimit

theorem Tests.sound {b : Local d} (h : Tests a m c b) : PathCheck a m c (physical b) := by
  refine ⟨h.edges.sound,?_,?_,?_,h.sizePosition,h.sizeFrame,h.nonnegative⟩
  · simp only [physical,force]
    exact h.center.sound
  · intro i j k
    simp only [physical,orbit,line,halve_size]
    exact h.position i j k
  · intro i
    simp only [physical,tangent]
    exact (h.variation i).sound

end SJSUScaled
end
