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

end KAM.LG00Cert
