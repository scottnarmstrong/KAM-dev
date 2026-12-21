/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.Predicates
public import SJSUFull.Arithmetic.PlanarSummary

/-!
Input types for a replay of the planar calculation. Only unbounded integers enter
the tests. No Newton step, Taylor algorithm or floating point inverse is trusted.
-/

public section
namespace SJSUReplay

abbrev Body := Fin 3
abbrev Axis := Fin 2
abbrev Slot := Axis × Body × Axis
abbrev Point := Slot → Int
abbrev Matrix := Slot → Point
abbrev Pair := Axis → Int
abbrev Track := Body → Axis → List Int
abbrev Fields := Body → Pair

@[expose] def all2 (f : Axis → Bool) := f 0 && f 1
@[expose] def all3 (f : Body → Bool) := f 0 && f 1 && f 2
@[expose] def all12 (f : Slot → Bool) :=
  all2 fun r => all3 fun i => all2 fun a => f (r,i,a)

/-- Evaluate the entries once before reusing them in different force components. -/
@[expose] def two {α : Type} (a b : α) (i : Axis) := if i = 0 then a else b
@[expose] def three {α : Type} (a b c : α) (i : Body) :=
  if i = 0 then a else if i = 1 then b else c

/-- Retaining the length prevents the compiler from erasing a table into
a function which recomputes its elements on every call. -/
structure Saved (α : Type) where
  get : α
  count : Nat

/-- Keep the table outside loops over its entries when compiling. -/
@[expose, noinline] def bindTable {α β : Type} (x : Saved α) (f : α → β) := f x.get

@[expose, noinline] def tab2 {α : Type} (f : Axis → α) : Saved (Axis → α) :=
  ⟨two (f 0) (f 1),2⟩
@[expose, noinline] def tab3 {α : Type} (f : Body → α) : Saved (Body → α) :=
  ⟨three (f 0) (f 1) (f 2),3⟩

@[expose] def tab12 {α : Type} (f : Slot → α) : Saved (Slot → α) :=
  let v := tab2 fun r => tab3 fun i => tab2 fun a => f (r,i,a)
  bindTable v fun g => ⟨fun j => ((g j.1).get j.2.1).get j.2.2,12⟩

@[expose] def six {α : Type} (a b c d e f : α) (i : Body) (k : Axis) : α :=
  if i = 0 then two a b k else if i = 1 then two c d k else two e f k

@[expose] def twelve {α : Type} (a b c d e f g h i j k l : α) (r : Slot) : α :=
  if r.1 = 0 then six a b c d e f r.2.1 r.2.2 else six g h i j k l r.2.1 r.2.2

@[expose] def solar : Int := 57697771968001532410172269982053284731643835879416
@[expose] def mass : Body → Int := three
  1395421454359699355236462166807131316178308733
  417750932494184055510557333919189086653117777
  63812728183446124399693176727058357456362995

@[expose] def epoch : Point := twelve
  (-7865190922737190399882293097408352329513980048005)
  (-1282401102443514524268308832194699067788151616484)
  11484071223205951164643549804583824089060390697810
  7168193877739647429803272080862057025797763011895
  (-26699011336645504931317867781064281142611265029121)
  (-1775919671172378625744554097849724690735215990489)
  600705266664877882871670849437318766096034310843
  (-3791569244402732127420164530150891598145038013230)
  (-1738627410610578603353967015343003295610492850978)
  2515614173504912606172453155835099703254941970932
  124242078286475837873828439260822426500551609382
  (-2196003014358806282518797981809782817346905529213)

@[expose] def initial (rev : Bool) : Point :=
  if rev then fun i => if i.1 = 0 then epoch i else -epoch i else epoch

structure Reading where
  w : Int
  a : Int
  e : Int

structure Vertex where
  z : Point
  f : Matrix
  inv : Matrix
  b : Nat
  p : Nat
  obs : Body → Reading

structure Edge where
  s : List Int
  w : List Int
  jac : Axis → Axis → List Int

/-- Only the upper triangle of a pair Jacobian is stored. -/
@[expose] def Edge.j (r : Edge) (i k : Axis) := r.jac (min i k) (max i k)

structure Jet where
  x : Track
  y : Slot → Track
  sun : Body → Edge
  pairData : Body → Body → Edge

@[expose] def Jet.pair (d : Jet) (i k : Body) := d.pairData (min i k) (max i k)

/-- Evaluate the three distinct contributions once, then use antisymmetry. -/
@[expose, noinline] def pairwise (g : Body → Body → Int) : Saved (Body → Body → Int) :=
  let a := g 0 1
  let b := g 0 2
  let c := g 1 2
  ⟨three (three 0 a b) (three (-a) 0 c) (three (-b) (-c) 0),3⟩

end SJSUReplay
