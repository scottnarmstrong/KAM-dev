/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Feed.Sound
public import SJSUFull.Giga.Grouping
public import SJSUFull.Ten.Grouping

/-!
Insert any direct block into a proof using outside hints elsewhere.
The same two vertices and the same absolute indices appear on each side.
-/

public section
namespace SJSUFeed
open SJSUTaylor SJSUReplay

variable {s t : Tick} {rev : Bool} {i : Nat} {p : Giga.Plan}

theorem tenBlock (h : Ten.block rev i s t = true) :
    ten.Segment rev (10000*i) (10000*(i+1)) s t := by
  obtain ⟨_,x,left,right,passed⟩ := Ten.isolated h
  have g := Ten.block_covers (x := x) (passed i (Nat.le_refl _) (by omega))
  rw [left,right] at g
  obtain ⟨v,a,b,hv⟩ := g
  refine ⟨?_,⟨by omega,v,a,b,?_⟩⟩
  · intro hi
    obtain rfl : i = 0 := by omega
    exact Ten.initial h
  intro k hk hk'
  obtain ⟨f,g,d⟩ := hv k hk hk'
  exact ⟨f,g,d⟩

theorem longBlock (h : Giga.block p rev i s t = true) :
    (long p).Segment rev (10000*i) (10000*(i+1)) s t := by
  obtain ⟨_,x,left,right,passed⟩ := Giga.isolated h
  have g := Giga.block_covers (x := x) (passed i (Nat.le_refl _) (by omega))
  rw [left,right] at g
  obtain ⟨v,a,b,hv⟩ := g
  refine ⟨?_,⟨by omega,v,a,b,?_⟩⟩
  · intro hi
    obtain rfl : i = 0 := by omega
    exact Giga.initial h
  intro k hk hk'
  obtain ⟨f,g,d⟩ := hv k hk hk'
  exact ⟨f,g,d⟩

end SJSUFeed
