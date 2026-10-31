/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import Mathlib.Tactic.Linarith

/-!
# LG00-CERT: facts over index ranges

`∀ j < m, P j` from one theorem per index, assembled by a balanced tree of `range_join` over
`range_one` leaves (the generated assembly modules), so no case split over hundreds of indices is
elaborated.
-/

@[expose] public section

namespace KAM.LG00Cert

theorem range_one {P : ℕ → Prop} (a : ℕ) (h : P a) : ∀ j, a ≤ j → j < a + 1 → P j := by
  intro j h1 h2
  obtain rfl : j = a := by omega
  exact h

theorem range_join {P : ℕ → Prop} {a c : ℕ} (b : ℕ) (h1 : ∀ j, a ≤ j → j < b → P j)
    (h2 : ∀ j, b ≤ j → j < c → P j) : ∀ j, a ≤ j → j < c → P j := by
  intro j h3 h4
  by_cases hb : j < b
  · exact h1 j h3 hb
  · exact h2 j (by omega) h4

theorem forall_lt_of_range {P : ℕ → Prop} {m : ℕ} (h : ∀ j, 0 ≤ j → j < m → P j) :
    ∀ j < m, P j :=
  fun j hj => h j (Nat.zero_le j) hj

/-- A property of every member of a literal list, as nested conjunctions (`⟨t₀, t₁, …, trivial⟩`). -/
def AllP {β : Type} (p : β → Prop) : List β → Prop
  | [] => True
  | g :: gs => p g ∧ AllP p gs

theorem AllP.nil {β : Type} {p : β → Prop} : AllP p [] := trivial

theorem AllP.cons {β : Type} {p : β → Prop} {g : β} {gs : List β} (h : p g) (t : AllP p gs) :
    AllP p (g :: gs) := ⟨h, t⟩

/-- A property of the four elements of `Fin 4`. -/
theorem forall_fin4 {P : Fin 4 → Prop} (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) (h₃ : P 3) : ∀ q, P q := by
  intro q
  match q with
  | 0 => exact h₀
  | 1 => exact h₁
  | 2 => exact h₂
  | 3 => exact h₃

theorem AllP.mem {β : Type} {p : β → Prop} : ∀ {gs : List β}, AllP p gs → ∀ g ∈ gs, p g
  | [], _, g, hg => absurd hg (by simp)
  | _ :: _, h, g, hg => by
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact h.1
    · exact AllP.mem h.2 g hg'

end KAM.LG00Cert
