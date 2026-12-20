/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Std

/-! Base 2^256 notation for long hexadecimal constants. -/

public section
namespace SJSUPacked

/-- Most significant word first. The proof tests the decoded values in full. -/
@[expose] def readWords (words : List Nat) : Nat :=
  words.foldl (fun x y ↦ (x <<< 256) + y) 0

end SJSUPacked
