/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalInputs

/-!
Numerical majorants for checking rational polynomial identities in the
two longer designs. This verifies the inequalities after the arithmetic
analysis. It makes no claim about executions of an external program.
-/

public section
namespace SJSULong.Majorants
open SJSURational

structure Design where
  stateDegree : ℕ
  matrixDegree : ℕ
  full : ℕ
  medium : ℕ
  matrixFull : ℕ
  matrixMedium : ℕ
  zeroBits : ℕ
  stateBits : ℕ
  matrixBits : ℕ
  stateUnit : ℚ
  matrixUnit : ℚ
  error : ℚ

@[expose] def small (k : ℕ) : ℚ := 1/2^k
@[expose] def h : ℚ := 1/4
@[expose] def tail (n : ℕ) : ℚ := h^n/(1-h)

@[expose] def ten : Design := ⟨78,46,28,52,10,28,128,140,76,small 160,small 96,5⟩
@[expose] def billion : Design := ⟨92,55,42,69,17,34,168,168,85,small 224,small 104,8⟩

@[expose] def through (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => f 0
  | n+1 => through f n + f (n+1)

variable (d : Design)

@[expose] def product (n : ℕ) (a b : ℚ) : ℚ :=
  if n < d.full then d.error*d.stateUnit
  else if n < d.medium then (a+b+3)*d.matrixUnit
  else (a+b+2)*small 49

@[expose] def transport (n : ℕ) : ℚ :=
  if n < d.matrixFull then 2*d.matrixUnit
  else if n < d.matrixMedium then 17*small 55+d.matrixUnit
  else 17*small 24

@[expose] def initial : ℚ :=
  small d.zeroBits + (1024*(65*d.error+d.error)+2*d.error+81)*d.stateUnit

@[expose] def square : ℚ :=
  let p := d.stateDegree
  through (fun n => 2*(n+1)*product d n 64 64*h^n) p + 2*(p+3)*64^2*tail (p+1)

@[expose] def differential : ℚ :=
  let p := d.stateDegree
  through (fun i =>
    let n := i+1
    (small d.stateBits + 2*n*d.error*d.stateUnit + 3*n*n*product d n 1024 4)*h^i)
    (p-1) + 6*p*(p+1)*1024*4*tail p

@[expose] def center : ℚ :=
  let p := d.stateDegree
  let e := through (fun n => (n+1)*product d n 64 4*h^n) p + (p+1)*64*4*tail (p+1)
  2*e + (small d.stateBits + 5*d.error*d.stateUnit)/(1-h) + 5000*d.stateUnit

@[expose] def jacobian : ℚ :=
  let p := d.stateDegree
  let m := d.matrixDegree
  let j := through (fun n => (small d.matrixBits+125000*(n+1)*d.matrixUnit)*h^n) m +
    ((m+1)*1024*8+(p+1)*4*24000)*tail (m+1)
  2*j + 28*square d

@[expose] def frame : ℚ :=
  let m := d.matrixDegree
  let e := through (fun n => (small d.matrixBits+6*(n+1)*transport d n)*h^n) m
  12*(e+6*(m+1)*8^2*tail (m+1)+6*11*256*d.matrixUnit)

@[expose] def meets (a : Limits) : Prop :=
  d.stateUnit = a.mass ∧ initial d < a.initial ∧ square d ≤ a.square ∧
  differential d ≤ a.differential ∧ jacobian d ≤ a.jacobian ∧
  center d ≤ a.center ∧ frame d ≤ a.frame ∧ 12*11 ≤ a.position

theorem tenFits : meets ten Ten.limits := by
  unfold meets
  repeat' apply And.intro
  all_goals decide +kernel

theorem billionFits : meets billion Billion.limits := by
  unfold meets
  repeat' apply And.intro
  all_goals decide +kernel

end SJSULong.Majorants
