/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Taylor.Axes
public import SJSUFull.Replay.Generator

/-! Boolean experiment from either initial frame. No termination result or proof
of acceptance at any specified number of steps is asserted by these definitions. -/

public section
namespace SJSUTaylor

@[expose] def algorithm : SJSUReplay.Method Tick := ⟨observe,next⟩

@[expose, noinline] def verify (rev : Bool) (n : Nat) :=
  algorithm.run rev n (origin rev)

@[expose, noinline] def verifyBoth (n : Nat) :=
  verify false n && verify true n

end SJSUTaylor
