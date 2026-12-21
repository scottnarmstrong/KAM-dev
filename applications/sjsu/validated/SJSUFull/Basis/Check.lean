/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/-!
An integer direction at one stored frame and one output row at a second.
The allowance p/q controls variation in frame coordinates on the intervening
trajectory. Its analytical justification is separate.
-/

public section
namespace SJSUBasis

structure Witness (n : Nat) where
  input : Fin n → Fin n → Int
  row : Fin n → Int
  dir : Fin n → Int
  target : Fin n
  d : Int
  w : Int
  p : Int
  q : Int

variable {n : Nat}

@[expose] def dot (a b : Fin n → Int) : Int := (List.ofFn fun i => a i * b i).sum

@[expose] def size (a : Fin n → Int) : Int :=
  (List.ofFn fun i => ((a i).natAbs : Int)).sum

@[expose] def leAll (a : Fin n → Int) (m : Int) : Bool :=
  (List.ofFn a).all fun x => decide ((x.natAbs : Int) ≤ m)

@[expose] def test (a : Witness n) (lower : Int) : Bool :=
  decide (0 < a.d) && decide (0 < a.q) && decide (0 ≤ a.p) &&
    decide (0 ≤ a.w) && leAll a.dir a.w &&
    leAll (fun i => dot (a.input i) a.dir) a.d &&
    decide (lower*a.d*a.q + size a.row*a.w*a.p ≤ ((dot a.row a.dir).natAbs : Int)*a.q)

end SJSUBasis
