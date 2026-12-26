/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Distance
public import SS9Wide.Full
public import SS9Wide.Limit

/-!
# The public conclusions of the post-processing step

The new statements use the same physical time unit, constants, origin,
reference axes, and quantification over real times as SS9L.Size.Detailed.
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 SS9L SS9L.Size Set

structure Result : Prop where
  nearby : ∀ x₀ : State 3, ‖x₀ - initial‖ ≤ 3/10^28 → Detailed x₀ 1000000
  independent : ∀ x₀ : State 3, InBox widths (1/10^30) (x₀ - initial) → Detailed x₀ 1000000
  shaped : ∀ x₀ : State 3, costOf (shift x₀) ≤ allowance → Detailed x₀ 1000000
  frame_box : ∀ c : State 3, ‖c‖ ≤ 15/10^23 →
    Detailed (initial + scale 32 (Join.act Join.Later.first c)) 1000000
  family : ∀ x₀ : State 3, ‖x₀ - initial‖ ≤ 3/10^28 →
    ∃ x : ℝ → State 3, x 0 = x₀ ∧ Follows acceleration x 0 1000000 ∧
      (∀ y, y 0 = x₀ → Follows acceleration y 0 1000000 → EqOn x y (Icc 0 1000000)) ∧
      ∀ s τ, Allowed s τ 1000000 → Detailed (dilate s (x τ)) 1000000
  displaced : ∃ x : ℝ → State 3, x 0 = initial ∧ Follows acceleration x 0 1000000 ∧
    7500000 < metres * ((dilate stretch (x delay)).1 2 0 - initial.1 2 0) ∧
      Detailed (dilate stretch (x delay)) 1000000

theorem result {n m : ℕ} {u v w z : SS9.Wide.Node} (h : Part 0 19200000 n u v)
    (g : Part 19200000 128000000 m w z) (matchFrames : Interface u v w) : Result :=
  ⟨Full.nearby h g matchFrames, independent h g matchFrames,
    shaped h g matchFrames, frame_box h g matchFrames, Full.family h g matchFrames,
    displaced h g matchFrames⟩

end SS9Wide
end
end
