/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Std

/-!
Numerical majorants for full-step polynomial residuals in the two models.
These are inequalities about rational numbers. The proof that they dominate
the errors incurred by the checker is in the technical note.
-/

public section
namespace SJSUEstimates

@[expose] def sumFirst (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => sumFirst f n + f n

@[expose] def small (n : Nat) : Rat := 1/2^n
@[expose] def h : Rat := 1/4
@[expose] def tail (n : Nat) : Rat := h^n/(1-h)
@[expose] def u : Rat := small 160
@[expose] def v : Rat := small 96
@[expose] def product (n : Nat) (a b : Rat) : Rat :=
  if n < 24 then 5*u else if n < 44 then (a+b+3)*v else (a+b+2)*small 49

@[expose] def transportProduct (n : Nat) : Rat :=
  if n < 6 then 2*v else if n < 24 then 17*small 55+v else 17*small 24

@[expose] def squareError (d : Rat) : Rat :=
  sumFirst (fun n => d*(n+1)*product n 64 64*h^n) 73 + d*75*64^2*tail 73

/-- The index of the differentiated coefficient is n = i+1. -/
@[expose] def radialError : Rat :=
  sumFirst (fun i =>
    let n : Nat := i+1
    (small 128 + 10*n*u + 3*n*n*product n 1024 4)*h^i) 72 +
    6*72*73*1024*4*tail 72

@[expose] def weightError (d : Rat) : Rat :=
  (small 127/39 + 20*h*radialError)/10 + 2*squareError d

@[expose] def edgeError (d : Rat) : Rat :=
  sumFirst (fun n => (n+1)*product n 64 4*h^n) 73 + 73*64*4*tail 73 + 86*weightError d

@[expose] def stateError (d : Rat) : Rat :=
  2*edgeError d + (small 128 + 25*u)/(1-h) + 5000*u

@[expose] def jacobianIdentity : Rat :=
  (small 68 + 100000*43*v)/(1-h) + (43*1024*8 + 73*4*20000)*tail 43

@[expose] def edgeJacobian (d : Rat) : Rat :=
  jacobianIdentity/5 + 2*weightError d + 4*squareError d

@[expose] def assembledJacobian (d : Rat) : Rat := 2*edgeJacobian d + 256*v
@[expose] def frameLow (N : Rat) : Rat :=
  sumFirst (fun n => (small 68 + N*(n+1)*transportProduct n)*h^n) 43

@[expose] def frameError (d : Rat) : Rat :=
  let N := 3*d
  2*N*(frameLow N + N*43*8^2*tail 43 + N*11*assembledJacobian d)

theorem radialZero :
    small 128 + (1024*(65*5+5)+5+5+81)*u < small 127 := by decide +kernel

theorem squareBound : squareError 3 < 15/10^38 := by decide +kernel
theorem weightBound : weightError 3 < 974/10^37 := by decide +kernel
theorem statePlanar : stateError 2 < 168/10^34 := by decide +kernel
theorem stateSpatial : stateError 3 < 168/10^34 := by decide +kernel
theorem variationPlanar : frameError 2 < 126/10^18 := by decide +kernel
theorem variationSpatial : frameError 3 < 282/10^18 := by decide +kernel

end SJSUEstimates
