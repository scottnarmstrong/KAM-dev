/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Series

/-! Packed integer arithmetic for the kernel. -/
public section
namespace SJSUWords
open SJSUReplay SJSUReplay.Radix

@[expose] def repeatWord (w b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => b + (repeatWord w b n <<< (w+1))

@[expose] def limit (w b n : Nat) := repeatWord w (2^(b+1)-1) n
@[expose] def offset (w b n : Nat) := repeatWord w (2^b) n
@[expose] def valid (w b n x : Nat) := (x &&& limit w b n) == x

@[expose] def split (w : Nat) : Nat → Nat → Nat → List Int
  | 0, _, _ => []
  | n+1, x, y => (((x%radix w:Nat):Int)-((y%radix w:Nat):Int)) ::
    split w n (x/radix w) (y/radix w)

@[expose] def unpack (w b n x : Nat) := split w n x (offset w b n)
@[expose] def code (w b n x : Nat) : Int := (x:Int)-(offset w b n:Int)

@[expose] def bit (f : Nat → Nat) (k i : Nat) := f i / 2^k % 2

@[expose] def selector (w : Nat) (f : Nat → Nat) (k : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => (if bit f k i = 0 then 0 else radix w-1) +
      (selector w f k n (i+1) <<< (w+1))

@[expose] def applyWeights (w : Nat) (f : Nat → Nat) : Nat → List Int → Int
  | _, [] => 0
  | i, a::c => (f i:Int)*a+(radix w:Int)*applyWeights w f (i+1) c

@[expose] def scale (w n : Nat) (f : Nat → Nat) (x y : Nat) : Nat → Int
  | 0 => 0
  | k+1 =>
    let m := selector w f k n 0
    scale w n f x y k + 2^k * (((x &&& m:Nat):Int)-((y &&& m:Nat):Int))

@[expose] def falling (j : Nat) := j*(j-1)

@[expose] def once (w b n x : Nat) : Int :=
  scale w n id x (SJSUWords.offset w b n) 8 / (radix w:Int)

@[expose] def twice (w b n x : Nat) : Int :=
  scale w n falling x (SJSUWords.offset w b n) 16 / (radix w:Int)^2

@[expose] def atEnd (w n : Nat) (p : Int) : Int :=
  let b : Int := radix w
  (p*4^n + b) % (4*b-1) - b

@[expose] def endpoint (w n : Nat) (p z : Int) : Bool :=
  decide (((atEnd w n p - z*4^n).natAbs : Int) ≤ 2*4^n)

@[expose] def clip (w b n x : Nat) := x &&& limit w b n
@[expose] def coeffs (w b n x : Nat) := unpack w b n (clip w b n x)
@[expose] def value (w b n x : Nat) := code w b n (clip w b n x)
@[expose] def slope (w b n x : Nat) := once w b n (clip w b n x)
@[expose] def accel (w b n x : Nat) := SJSUWords.twice w b n (clip w b n x)
@[expose] def lead (w b n x : Nat) : Int := (clip w b n x % radix w : Nat) - (2:Int)^b
@[expose] def next (w b n x : Nat) : Int :=
  (clip w b n x / radix w % radix w : Nat) - (2:Int)^b

abbrev Table := Body → Axis → Nat

@[expose] def rows (w b n : Nat) (p : Table) : Track := fun i a => coeffs w b n (p i a)
@[expose] def fields (w b n : Nat) (p : Table) : Fields := fun i a => value w b n (p i a)

structure Interaction where
  s : Nat
  w : Nat
  jac : Axis → Axis → Nat

@[expose] def Interaction.j (r : Interaction) (i k : Axis) := r.jac (min i k) (max i k)

@[expose] def Interaction.read (r : Interaction) : Edge :=
  ⟨coeffs 543 330 149 r.s, coeffs 543 162 73 r.w, fun i k => coeffs 383 99 43 (r.jac i k)⟩

structure Input where
  x : Table
  y : Slot → Table
  sun : Body → Interaction
  pairData : Body → Body → Interaction

@[expose] def Input.pair (d : Input) (i k : Body) := d.pairData (min i k) (max i k)

@[expose] def Input.read (d : Input) : Jet where
  x := rows 543 165 75 d.x
  y j := rows 383 99 45 (d.y j)
  sun i := (d.sun i).read
  pairData i k := (d.pairData i k).read

@[expose] def ends (w b n : Nat) (p : Table) (u v : Point) :=
  all3 fun i => all2 fun a =>
    let x := p i a
    (lead w b n x == u (0,i,a)) && (next w b n x == u (1,i,a)) &&
      endpoint w n (value w b n x) (v (0,i,a)) &&
      endpoint w (n-1) (slope w b n x) (v (1,i,a))

@[expose] def joins (d : Input) (u v : Vertex) :=
  ends 543 165 75 d.x u.z v.z &&
    all12 fun j => ends 383 99 45 (d.y j) (fun i => u.f i j) (fun i => v.f i j)

@[expose] def radial (d : Pair) (r : Interaction) (star : Bool) :=
  let s := value 543 330 149 r.s
  let w := value 543 162 73 r.w
  let a := lead 543 330 149 r.s
  let b := lead 543 162 73 r.w
  let cap := if star then a.toNat/4 else (3*a.toNat)/2
  decide ((if star then 22 else 10 : Int)*2^320 < a) &&
  decide (a ≤ 1024*2^320) && SJSUPacked.lanes (encode 895 r.read.s-a) 148 cap 1 &&
  weighted 543 (s-square d) 148 320 15 (10^38) &&
  decide ((a^3*b^2-solar^2*2^960).natAbs ≤ 2^(1280-126)) && decide (0 < b) &&
  weighted 543 (2*s*slope 543 162 73 r.w+3*slope 543 330 149 r.s*w) 219 480 2 (10^34)

@[expose] def interaction (d : Pair) (r : Interaction) (star : Bool) : Bool :=
  let s := square d
  let w := value 543 162 73 r.w
  radial d r star &&
    all2 fun i => all2 fun k =>
      decide (k < i) || jacobianCost (s*encode 543 (r.read.j i k)*2^64 - w*factor d i k)

@[expose] def interactions (d : Input) (x : Fields) :=
  all3 (fun i => interaction (x i) (d.sun i) true) &&
  all3 fun i => all3 fun k => decide (k ≤ i) ||
    interaction (SJSUReplay.offset x i k) (d.pair i k) false

@[expose] def dynamics (d : Input) (x : Fields) :=
  all2 fun a =>
    let f := tab3 fun i => value 543 162 73 (d.sun i).w * x i a
    let g := pairwise fun i k => value 543 162 73 (d.pair i k).w * (x i a - x k a)
    bindTable g fun l => bindTable f fun h => all3 fun i =>
      weighted 543 (accel 543 165 75 (d.x i a)*2^320 + combine i h (l i)) 146 480 5 (10^34)

@[expose] def jacobian (r : Interaction) : Tensor :=
  fun i k => value 383 99 43 (r.j i k)

@[expose] def matrix (r : Interaction) : Saved Tensor := ⟨jacobian r,4⟩

@[expose] def column (p : Table) : Saved Fields := ⟨fields 383 99 45 p,6⟩

@[expose] def evolution (d : Input) :=
  let sun := tab3 fun i => matrix (d.sun i)
  let pair := tab3 fun i => tab3 fun k => matrix (d.pair i k)
  bindTable sun fun s => bindTable pair fun p => all12 fun j =>
    bindTable (column (d.y j)) fun y =>
    all2 fun a =>
      let f := tab3 fun i => act (s i).get a (y i)
      let g := pairwise fun i k => act ((p i).get k).get a (SJSUReplay.offset y i k)
      bindTable g fun l => bindTable f fun h => all3 fun i =>
        transportCost (accel 383 99 45 (d.y j i a)*2^256 + combine i h (l i))

@[expose] def step (d : Input) (u v : Vertex) :=
  let x := fields 543 165 75 d.x
  joins d u v && interactions d x && dynamics d x && evolution d

@[expose] def test (r : PlanarSummary.Row) (u : Vertex) (d : Input) (v : Vertex) :=
  decide (u.b ≤ (r.frame+1)*2^48) && decide (v.p ≤ r.inverse) &&
    vertex v && step d u v

@[expose] def body (s w a b c : Nat) : Interaction :=
  ⟨s,w,two (two a b) (two b c)⟩

@[expose] def supply (x : Table) (y : Slot → Table) (a b c d e f : Interaction) : Input :=
  ⟨x,y,three a b c,three (three a d e) (three d b f) (three e f c)⟩

end SJSUWords
