/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Newton
public import Sensitivity
import Mathlib.Tactic.NormNum

/-!
# Apply the inverse recovery test at the saved frames

The first 54 words are the rows of the input frame, the next 54
are the proposed inverse. The product test uses integer arithmetic.
-/
@[expose] public section
namespace SS9L.Recovery
open SS9 SS9.Bands SS9.Join SS9.Wide SS9L.Shared SS9L.Refinement
open Sensitivity (wide times)
set_option exponentiation.threshold 8192

def base (s : String) : Rows := (Sensitivity.entry s).full
def seed (s : String) : Rows := (Sensitivity.entry s).sample

def check (G P : Rows) : Bool :=
  let v := (store 54 (wide G)).read
  every (fun i ↦
    decide (Frames.norm (v i) ≤ (unit:Int)) &&
    decide (Frames.norm (Frames.row (P i)) ≤ 563000000*(unit:Int)) &&
    decide (1000*Frames.norm ((unit:Int)^2 * 2^(320*i) - times P v i) ≤ (unit:Int)^2)) 54

def all : List String → Bool
  | [] => true
  | s :: t =>
    let pair := Sensitivity.entry s
    check pair.full pair.sample && all t

theorem correct {G P : Rows} (h : check G P = true) : Good G P := by
  simp only [check,table_eq] at h
  have H (i : ℕ) (hi : i < 54) := every_at h i hi
  simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at H
  have residual := Sensitivity.constantResidual ⟨G,G⟩ P
  dsimp only at residual
  refine ⟨?_,Sensitivity.plain' P 563000000 (fun i hi ↦ (H i hi).2.1),
    residual (fun i hi ↦ (H i hi).2.2)⟩
  have u := Sensitivity.plain' G 1
  simp only [Nat.cast_one,one_mul] at u
  exact u (fun i hi ↦ (H i hi).1)

structure Tested (l : List String) (n : ℕ) : Prop where
  length : l.length = n
  holds : ∀ s ∈ l, Good (base s) (seed s)

theorem tested {l : List String} (pass : all l = true) : Tested l l.length := by
  refine ⟨rfl,?_⟩
  induction l with
  | nil => simp
  | cons s t ih =>
    rw [all] at pass
    obtain ⟨q,r⟩ := Bool.and_eq_true_iff.mp pass
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact correct q
    · exact ih r w hw

variable {l r : List String} {m n : ℕ}

theorem Tested.join (p : Tested l m) (q : Tested r n) : Tested (l++r) (m+n) := by
  refine ⟨by rw [List.length_append,p.length,q.length],?_⟩
  intro s hs
  exact Or.elim (List.mem_append.mp hs) (p.holds s) (q.holds s)

theorem Tested.recover (p : Tested l m) (s : String) (hs : s ∈ l) (F : Rows)
    (state : ℕ → ℤ) (err : ∀ x, ‖act F x - act (base s) x‖ ≤ 23/10^11 * ‖x‖) :
    (∀ i, refineThree F (seed s) i < 2^(128*54)) ∧
    Frames.frame ⟨state,F,refineThree F (seed s)⟩ = true :=
  Refinement.nearby (p.holds s hs) state err

end SS9L.Recovery
end
