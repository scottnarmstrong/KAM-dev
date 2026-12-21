/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.PackedInput.Chain

/-!
Insert zero bits between successive coefficient words. This operation
only proposes an input for the packed checker. Its output is tested in full.
-/

public section
namespace SJSUWords
open SJSUReplay

@[expose] def ix (s : Slot) : Nat := s.1.val*6+s.2.1.val*2+s.2.2.val

@[expose] def item (width : Nat) (x i : Nat) : Int :=
  ((((x >>> (width*i)) % 2^width : Nat) : Int)-2^(width-1))

@[expose] def node (z f p b c y : Nat) : Vertex :=
  ⟨fun i => item 168 z (ix i),fun i j => item 104 f (12*ix i+ix j),
    fun i j => item 64 p (12*ix i+ix j),b,c,
    fun j => ⟨item 104 y (3*j.val),item 104 y (3*j.val+1),item 104 y (3*j.val+2)⟩⟩

@[expose] def copies (stride total : Nat) : Nat := (2^total-1)/(2^stride-1)

@[expose] def spread (b w total : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x =>
    let len := b*2^k
    let mask := (((2^len-1) <<< len) * copies (w*2^(k+1)) total)
    let hi := x &&& mask
    spread b w total k (x-hi + (hi <<< ((w-b)*2^k)))

@[expose] def position (x : Nat) : Nat := spread 166 544 (544*128) 7 x
@[expose] def variation (x : Nat) : Nat := spread 100 384 (384*64) 6 x
@[expose] def radialForce (x : Nat) : Nat := spread 163 544 (544*128) 7 x
@[expose] def separation (x : Nat) : Nat :=
  (spread 171 544 (544*128) 7 x <<< 160) +
    (copies 544 (544*76) <<< (544*73+330))

@[expose] def expand (f : Nat → Nat) (p : Table) : Table := fun i a => f (p i a)

@[expose] def interactionData (s w a b c : Nat) : Interaction :=
  body (separation s) (radialForce w) (variation a) (variation b) (variation c)

@[expose] def proposed (x : Table) (y : Slot → Table) (a b c d e f : Interaction) : Input :=
  supply (expand position x) (fun j => expand variation (y j)) a b c d e f

end SJSUWords
