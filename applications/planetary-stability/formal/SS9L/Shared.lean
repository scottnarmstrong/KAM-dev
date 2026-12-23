/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Basic

/-!
# Shared evaluations in the integer proof

A finite array and the function defining its entries have the same
values, including the fallback outside the array. All the equality
proofs below quantify over arbitrary proposals.
-/
@[expose] public section
namespace SS9L.Shared
open SS9 SS9.Bands SS9.Wide

structure Stored (α : Type) where
  read : α
  count : Nat

@[noinline] def store {α : Type} (n : Nat) (f : Nat → α) : Stored (Nat → α) :=
  let a := Array.ofFn fun i : Fin n ↦ f i.val
  ⟨fun i ↦ if h : i < n then a[i]'(by simpa only [a,Array.size_ofFn] using h) else f i,n⟩

theorem table_eq {α : Type} (n : Nat) (f : Nat → α) : (store n f).read = f := by
  funext i
  simp [store]

abbrev Matrix (α : Type) := Nat → Nat → α

@[noinline] def grid {α : Type} (n m : Nat) (f : Matrix α) : Stored (Matrix α) :=
  let rows := store n (fun i ↦ store m (f i))
  ⟨fun i j ↦ (rows.read i).read j,n⟩

theorem grid_eq {α : Type} (n m : Nat) (f : Matrix α) : (grid n m f).read = f := by
  simp only [grid,table_eq]

def coords (v : Node) := grid 54 54 (Join.elem v.frame)

def frame (v : Node) : Bool :=
  let f := (coords v).read
  let p := (grid 54 54 (Join.elem v.inverse)).read
  every (fun i ↦
    let size (a : Matrix Int) := Join.sumTo (fun j ↦ (a i j).natAbs) 54
    let e := Join.sumTo (fun j ↦ ((if i = j then (coarse:Int)^2 else 0) -
      Join.sumTo (fun k ↦ p i k * f k j) 54).natAbs) 54
    decide (100 * size f ≤ 220 * (coarse : Int)) &&
    decide (size p ≤ 649995000 * (coarse : Int)) &&
    decide (10^6 * e ≤ 6 * (coarse : Int)^2)) 54

theorem frame_eq (v : Node) : frame v = every (frameRow v) 54 := by
  simp only [frame,coords,grid_eq]
  rfl

/-- Cache the direct solar term and the entire indirect sum for each axis. -/
@[noinline] def assembled (f : Nat → Nat → Nat → Word) : Stored (Matrix Word) :=
  let solar := (grid 9 3 (fun i a ↦ f i 9 a)).read
  let indirect := (store 3 (fun a ↦ Word.sum (fun j ↦ (solar j a).scale (weight j)) 9)).read
  ⟨fun i a ↦
    let dir := Word.sum (fun j ↦ if j = i then .constant 0 else (f i j a).scale (weight j)) 9
    ((((solar i a).scale denom).plus (indirect a)).plus dir).neg,9⟩

theorem assembled_eq (f : Nat → Nat → Nat → Word) :
    (assembled f).read = fun i a ↦ assemble (fun u v ↦ f u v a) i := by
  simp only [assembled,grid_eq,table_eq]
  rfl

def dx (x : Matrix Word) (i j a : Nat) : Word :=
  if j = 9 then x i a else (x i a).minus (x j a)

def positions (p : Piece) (v w : Node) : Bool :=
  let x := (grid 9 3 p.X).read
  let W := (grid 9 10 p.W).read
  let acc := (assembled (fun i j a ↦ (W i j).times (dx x i j a))).read
  every (fun i ↦ every (fun a ↦
    let l := p.pos i a
    let lhs := Word.prep large (deriv p.inv (deriv p.inv l))
    connection p.inv l v.state w.state (axis i a) &&
      ((acc i a).minus (lhs.scale (fine*denom : Nat))).le large (fine*fine*denom) 3 (10^39)) 3) 9

theorem positions_eq (p : Piece) (v w : Node) :
    positions p v w = every (p.nominal v w) 9 := by
  simp only [positions,grid_eq,assembled_eq]
  rfl

def radial (s w : Word) : Word :=
  let main := ((s.times s).times s).times (w.times w)
  (main.scale (solarDen^2 : Nat)).minus (.constant (solarNum^2*fine^8 : Nat))

def distances (k j : Nat) (s w : Word) : Bool :=
  let n := s.size large
  let z := low large s.code
  let l := z + z.natAbs - n
  decide (s.bound < large) && decide (w.bound < large) && decide (0 ≤ w.lower large) &&
    decide ((if j = 9 then 750 else 159) * (fine:Int)^2 ≤ 10000*l) &&
    decide (((Bands.low k : Int)*2000+1)^2 * (fine:Int)^2 ≤ (2*10^9)^2 * l) &&
    decide (0 ≤ (Bands.high k : Int)*2000-1) &&
    decide ((2*10^9)^2 * (n : Int) ≤ ((Bands.high k : Int)*2000-1)^2 * (fine:Int)^2)

def edgeTest (x : Nat → Word) (w : Word) (tide : Matrix (List Int)) (i j : Nat) : Bool :=
  let s := Word.sum (fun a ↦ (x a).times (x a)) 3
  let m := Piece.allowance s
  distances (edge i j) j s w &&
    (radial s w).le large (fine^8*solarDen^2) m (if j = 9 then 10^41 else 10^39) &&
    every (fun a ↦ every (fun u ↦
      let g := (Word.prep large (tide a u)).scale (2^64 : Nat)
      let r := if a = u then s else Word.constant 0
      let num := r.minus (((x a).times (x u)).scale 3)
      ((s.times g).minus (num.times w)).le large (fine^3) m (if j = 9 then 10^22 else 10^20)) 3) 3

def fields (p : Piece) : Bool :=
  let x := (grid 9 3 p.X).read
  every (fun n ↦
    let i := n/10
    let j := n%10
    i == j || edgeTest (store 3 (dx x i j)).read (p.W i j) (p.tide i j) i j) 90

theorem fields_eq (p : Piece) : fields p = every p.interact 90 := by
  simp only [fields,grid_eq,table_eq]
  rfl

abbrev Tide := Matrix (Matrix Word)

@[noinline] def tidal (p : Piece) : Stored Tide :=
  let cached := grid 9 10 (fun i j ↦ grid 3 3 (p.J i j))
  ⟨fun i j ↦ (cached.read i j).read,90⟩

@[noinline] def column (p : Piece) (v w : Matrix Int) (J : Tide) (k : Nat) : Stored (Nat → Bool) :=
  let poly := (grid 9 3 (p.var k)).read
  let Y := (grid 9 3 (fun i a ↦ Word.prep small (poly i a))).read
  let acc := (assembled (fun i j a ↦ Word.sum (fun u ↦ (J i j a u).times (dx Y i j u)) 3)).read
  ⟨fun i ↦ every (fun a ↦
    let l := poly i a
    let lhs := Word.prep small (deriv p.inv (deriv p.inv l))
    connection p.inv l (fun z ↦ v z k) (fun z ↦ w z k) (axis i a) &&
    (Y i a).le small coarse 8 1 &&
    ((acc i a).minus (lhs.scale (coarse*denom : Nat))).le small
      (coarse*coarse*denom) 2 (10^19)) 3,9⟩

def columns (p : Piece) (v w : Node) : Bool :=
  let y := coords v
  let z := coords w
  let j := tidal p
  let f := store 54 (column p y.read z.read j.read)
  every (fun n ↦ (f.read (n/9)).read (n%9)) 486

theorem columns_eq (p : Piece) (v w : Node) :
    columns p v w = every (p.transport v w) 486 := by
  simp only [columns,coords,tidal,table_eq,grid_eq,column,assembled_eq]
  rfl

@[noinline] def verify (p : Piece) (v w : Node) : Bool :=
  frame v && frame w && positions p v w && fields p && columns p v w

theorem verify_eq (p : Piece) (v w : Node) : verify p v w = full p v w := by
  rw [verify,frame_eq,frame_eq,positions_eq,fields_eq,columns_eq]
  rfl

end SS9L.Shared
end
