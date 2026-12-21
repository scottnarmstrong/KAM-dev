/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Long.Majorants

/-!
Numerical majorants for the shorter polynomials in the variable t/2.
Only the coefficient estimates are checked here. The inequalities
refer to the same rational tests as the original billion-year design.
-/

public section
namespace SJSUScaled.Bounds
open SJSURational SJSULong.Majorants

@[expose] def profile : Design := ⟨61,36,26,45,12,22,168,168,85,small 224,small 104,8⟩
@[expose] def r : ℚ := 1/8
@[expose] def rest (n : ℕ) : ℚ := r^n/(1-r)
@[expose] def p := profile.stateDegree
@[expose] def m := profile.matrixDegree

@[expose] def squareError : ℚ :=
  through (fun n => 2*(n+1)*product profile n 64 64*r^n) p +
    2*(p+3)*64^2*rest (p+1)

/-- The first derivative in the physical time has the additional factor 1/2. -/
@[expose] def radialError : ℚ :=
  (through (fun i =>
    let n := i+1
    (small 168 + 2*n*8*small 224 + 3*n*n*product profile n 1024 4)*r^i)
    (p-1) + 6*p*(p+1)*1024*4*rest p)/2

@[expose] def stateError : ℚ :=
  let e := through (fun n => (n+1)*product profile n 64 4*r^n) p +
    (p+1)*64*4*rest (p+1)
  2*e + (small 168+5*8*small 224)/(1-r) + 5000*small 224

@[expose] def jacobianError : ℚ :=
  let j := through (fun n => (small 85+125000*(n+1)*small 104)*r^n) m +
    ((m+1)*1024*8+(p+1)*4*60000)*rest (m+1)
  2*j + 28*squareError

@[expose] def frameError : ℚ :=
  let e := through (fun n => (small 85+6*(n+1)*transport profile n)*r^n) m
  12*(e+6*(m+1)*8^2*rest (m+1)+6*11*256*small 104)

@[expose] def fits (a : Limits) : Prop :=
  profile.stateUnit = a.mass ∧ initial profile < a.initial ∧ squareError ≤ a.square ∧
  radialError ≤ a.differential ∧ jacobianError ≤ a.jacobian ∧
  stateError ≤ a.center ∧ frameError ≤ a.frame ∧ 12*11 ≤ a.position

theorem billion : fits Billion.limits := by
  unfold fits
  repeat' apply And.intro
  all_goals decide +kernel

theorem coefficient :
    1024 + 3*max (64^2) (2*64*16 + (p+2)*16^2) ≤ 60000 := by decide +kernel

end SJSUScaled.Bounds
