/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Tidal

/-!
# Reuse of the coefficient bounds across variation columns

Every tidal polynomial and every variation polynomial has a common
length and bound within its own family. Their actual coefficients still
enter the force sum separately for each edge and column.
-/
@[expose] public section
namespace SS9L.Raw
open SS9 SS9.Bands SS9.Wide SS9L.Shared

def field : Word := ⟨0,37,2^111⟩
def vector : Word := ⟨0,39,2^111⟩

def shape (i : Nat) : Word :=
  assemble (fun r t ↦ Coupled.dot (fun _ _ ↦ field) (dx (fun _ _ ↦ vector) r t) 0) i

@[noinline] def action (A : Matrix Word) (x : Nat → Word) : Stored (Nat → Int) :=
  let X := (x 0).code
  let Y := (x 1).code
  let Z := (x 2).code
  let a := (A 0 0).code
  let b := (A 0 1).code
  let c := (A 0 2).code
  let d := (A 1 1).code
  let e := (A 1 2).code
  let f := (A 2 2).code
  let pq := b * (Y-X)
  let pr := c * (Z-X)
  let qr := e * (Z-Y)
  let r0 := (a+b+c)*X + pq + pr
  let r1 := (b+d+e)*Y - pq + qr
  let r2 := (c+e+f)*Z - pr - qr
  ⟨fun i ↦ match i with
    | 0 => r0
    | 1 => r1
    | 2 => r2
    | i+3 => (Coupled.dot A x (i+3)).code,3⟩

@[noinline] def actions (J : Tide) (Y : Matrix Word) : Stored (Nat → Nat → Nat → Int) :=
  let a := grid 9 10 fun i j ↦
    if Coupled.flipped i j then (⟨fun _ ↦ 0,0⟩ : Stored (Nat → Int))
    else action (J i j) (dx Y i j)
  ⟨fun i j u ↦
    if Coupled.flipped i j then -(a.read j i).read u else (a.read i j).read u,45⟩

def templates := store 9 shape

@[noinline] def combine (f : Nat → Nat → Nat → Int) : Stored (Matrix Word) :=
  let ind := (store 3 (fun a ↦ Join.sumTo (fun j ↦ f j 9 a * weight j) 9)).read
  ⟨fun i a ↦
    let dir := Join.sumTo (fun j ↦ if j = i then 0 else f i j a * weight j) 9
    {templates.read i with code := -(f i 9 a * denom + ind a + dir)},9⟩

@[noinline] def column (p : Piece) (v w : Matrix Int) (J : Tide) (k : Nat) :
    Stored (Nat → Bool) :=
  let poly := (grid 9 3 (Dense.columnData p k)).read
  let Y := fun i a ↦ (poly i a).y
  let acc := (combine (actions J Y).read).read
  ⟨fun i ↦ every (fun a ↦
    let l := poly i a
    Spread.connection l (fun z ↦ v z k) (fun z ↦ w z k) (axis i a) &&
    Mask.variation l.y &&
    Mask.linear ((acc i a).minus (l.ddl.scale (coarse*denom : Nat)))) 3,9⟩

@[noinline] def columns (p : Piece) (v w : Node) : Bool :=
  let y := coords v
  let z := coords w
  let j := Tidal.tidal p
  let f := store 54 (column p y.read z.read j.read)
  every (fun n ↦ (f.read (n/9)).read (n%9)) 486

def test (p : Piece) (v w : Node) : Bool :=
  Frames.frame w && Bits.positions p v w && Bits.fields p && columns p v w

end SS9L.Raw
end
