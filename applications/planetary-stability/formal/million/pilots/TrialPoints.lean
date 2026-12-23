/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Samples
public import SS9L.SizeResult
import Mathlib.Tactic.NormNum

/-!
# Solutions for a finite collection of initial conditions

The date attached to a sample identifies its source. Each initial value
has its own time zero. We make no assertion about the orbit that
generated the list, or about endpoints of distinct experiments.
-/
@[expose] public section
namespace SS9L.Trial
open SS9 SS9.Bands SS9.Wide

abbrev Entry := Nat × String
abbrev Witness := Nat × String

def data (s : String) : Array Int × Read.Cursor := Read.wordsAt (Read.start s.toUTF8) 54

def point (e : Entry) : Node :=
  ⟨fun i ↦ (data e.2).1[i]?.getD 0, fun _ ↦ 0, fun _ ↦ 0⟩

def same (e : Entry) (v : Node) : Bool :=
  Read.finish (data e.2).2 && every (fun i ↦ (point e).state i == v.state i) 54

def test (e : Entry) (p : Witness) : Bool :=
  let raw := p.2.toUTF8
  same e (Read.node (Read.start raw)).1 && Sample.richer p.1 1 raw

def all : List Entry → List Witness → Bool
  | [], [] => true
  | e :: l, p :: w => test e p && all l w
  | _, _ => false

noncomputable def initial (e : Entry) : State 3 := localInitial (point e)

def Safe (e : Entry) : Prop :=
  ∀ x₀ : State 3, ‖x₀ - initial e‖ ≤ 1/10^32 → Size.Detailed x₀ (1/128)

structure Tested (l : List Entry) (n : Nat) : Prop where
  length : l.length = n
  orbit : ∀ a ∈ l, Safe a

structure Grid (l : List Entry) (t n : Nat) : Prop extends Tested l n where
  dates : l.map Prod.fst = List.range' t n 32000

variable {e : Entry} {v : Node} {p : Witness} {l r : List Entry} {n m t : Nat}

theorem same_initial (h : same e v = true) : initial e = localInitial v := by
  have H := (Bool.and_eq_true_iff.mp h).2
  have hp : (point e).point = v.point := by
    funext j
    exact congrArg (fun z : ℤ ↦ (z:ℚ)/fine)
      (beq_iff_eq.mp (every_at H _ (Join.address j).isLt))
  simp only [initial,localInitial,hp]

theorem safe (h : test e p = true) : Safe e := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨w,d⟩ := Sample.sampled Bulk.correct b
  let v := (Read.node (Read.start p.2.toUTF8)).1
  have pass : Size.Part 1 2 p.1 v w := ⟨by decide,by omega,fun _ ↦ d⟩
  intro x hx
  rw [same_initial a] at hx
  have H := pass.local_start (by decide) x hx
  norm_num at H
  exact H

theorem tested {w : List Witness} (h : all l w = true) : Tested l l.length := by
  refine ⟨rfl,?_⟩
  induction l generalizing w with
  | nil => simp
  | cons e l ih =>
    cases w with
    | nil => simp [all] at h
    | cons p w =>
      rw [all] at h
      obtain ⟨ok,next⟩ := Bool.and_eq_true_iff.mp h
      intro a ha
      rcases List.mem_cons.mp ha with he | rest
      · exact he.symm ▸ safe ok
      · exact ih next _ rest

theorem Tested.append (a : Tested l n) (b : Tested r m) : Tested (l ++ r) (n+m) := by
  refine ⟨by rw [List.length_append,a.length,b.length],?_⟩
  intro e h
  exact (List.mem_append.mp h).elim (a.orbit e) (b.orbit e)

theorem Grid.append (a : Grid l t n) (b : Grid r (t+32000*n) m) :
    Grid (l ++ r) t (n+m) := by
  exact ⟨a.toTested.append b.toTested,by rw [List.map_append,a.dates,b.dates,List.range'_append]⟩

theorem Grid.covers (h : Grid l t n) (i : Nat) (hi : i < n) :
    ∃ a ∈ l, a.1 = t+32000*i ∧ Safe a := by
  have mem : t+32000*i ∈ l.map Prod.fst := h.dates.symm ▸ List.mem_range'.mpr ⟨i,hi,rfl⟩
  obtain ⟨a,ha,e⟩ := List.mem_map.mp mem
  exact ⟨a,ha,e,h.orbit a ha⟩

theorem Tested.nominal (h : Tested l n) {e : Entry} (he : e ∈ l) :
    Size.Detailed (initial e) (1/128) := h.orbit e he _ (by simp)

end SS9L.Trial
end
