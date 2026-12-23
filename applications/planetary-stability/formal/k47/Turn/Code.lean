/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Bulk

/-!
# Four projected orbits in the Kepler-47 system

All tests use integers with the common denominator (mA + mB) 2^160
after expressing the stellar masses over a common denominator.
-/
@[expose] public section
namespace K47N.Turn
open K47.Packed K47.Log

def massB : Int := 683325315348590
def both : Int := 1914782520228699 + massB
def unitDen : Int := both * fine

/-- B relative to A, or a planet relative to the stellar centre. -/
def coord (v : Node) (i a : Nat) : Int :=
  both * v.state (a+3*i) - (if i = 0 then 0 else massB) * v.state a

def velTol (i : Nat) : Int := if i = 0 then 76 else 51
def gateTol (i : Nat) : Int := if i = 0 then 160 else 101

def signTest (y : Int) : Bool := decide (unitDen < 10^10 * (y.natAbs : Int))

def wide (x y vy : Int) (i : Nat) : Bool :=
  decide (150*unitDen < 1000*y) || decide (1000*y < -150*unitDen) ||
  decide (1000*x < -150*unitDen) ||
    (decide (150*unitDen < 1000*x) && decide (gateTol i * unitDen < 1000*vy))

def turning (x y vx vy : Int) (i : Nat) : Bool :=
  decide ((velTol i * ((x.natAbs : Int) + y.natAbs) + 85*unitDen)*unitDen <
      1000*(x*vy-y*vx))

def safe (v : Node) (i : Nat) : Bool :=
  let x := coord v i 0
  let y := coord v i 1
  let vx := coord v i 12
  let vy := coord v i 13
  signTest y && decide (100*(vx.natAbs : Int) < 41*unitDen) &&
    decide (100*(vy.natAbs : Int) < 41*unitDen) && wide x y vy i && turning x y vx vy i

def hit (v w : Node) (i : Nat) : Nat :=
  if 0 < coord v i 0 ∧ coord v i 1 < 0 ∧ 0 < coord w i 1 then 1 else 0

structure Tally where
  stars : Nat
  b : Nat
  d : Nat
  c : Nat
deriving DecidableEq, Repr

def tally (v w : Node) : Tally := ⟨hit v w 0,hit v w 1,hit v w 2,hit v w 3⟩
def Tally.plus (l r : Tally) : Tally := ⟨l.stars+r.stars,l.b+r.b,l.d+r.d,l.c+r.c⟩

/-- Skip the repeated boundary data in the stream. Check the last piece
against the prescribed right endpoint. All other nodes come from the stream. -/
def readCounts (test : Evaluation) (w : Node) :
    Nat → Nat → Node → Read.Cursor → Option Tally
  | 0, _, _, _ => none
  | n+1, t, v, s =>
    let (p,a) := Read.piece s
    let (z,b) := Read.node a
    let u := if n = 0 then w else z
    if b.ok && decide (ticks p ≤ t) && test p v u && every (safe v) 4 then
      if n = 0 then
        if t == ticks p && Read.finish b && every (safe w) 4 then some (tally v w)
        else none
      else
        (readCounts test w n (t-ticks p) u b).map (tally v u).plus
    else none

def acceptTurns (test : Evaluation) (i j n : Nat) (v w : Node) (k : Tally)
    (s : ByteArray) : Bool :=
  decide (i < j) && (i != 0 || anchor v) && Shared.frame v &&
    decide (readCounts test w n (2*(j-i)) v (Read.node (Read.start s)).2 = some k)

/-- Public statement of a local decision. Only the two endpoints, dates,
    step count and four totals are exported. -/
inductive Link (test : Evaluation) :
    Nat → Nat → Nat → Node → Node → Tally → Prop
  | single {i j n v w k s} (h : acceptTurns test i j n v w k s = true) :
      Link test i j n v w k
  | join {i j a n m u v w k l}
      (x : Link test i j n u v k) (y : Link test j a m v w l) :
      Link test i a (n+m) u w (k.plus l)

end K47N.Turn
end
