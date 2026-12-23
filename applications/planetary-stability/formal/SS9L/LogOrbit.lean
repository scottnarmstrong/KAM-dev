/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.JoinedPoint
public import SS9L.LogOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Separation and radial bounds for the physical trajectory
-/
@[expose] public section
noncomputable section
namespace SS9.Bands
open Coeff Edge Set Barycentric

def pairIndex (i j : Fin 9) : ℕ :=
  let a := min i.val j.val
  let b := max i.val j.val
  9 + a * (17-a) / 2 + (b-a-1)

theorem pair_index : ∀ i j : Fin 9, i ≠ j → 9 ≤ pairIndex i j ∧ pairIndex i j < 45 := by
  decide +kernel

theorem neptune_pluto : pairIndex 7 8 = 44 := by decide +kernel

def lowerAU (k : ℕ) : ℝ := (low k:ℝ) / 10^6
def upperAU (k : ℕ) : ℝ := (high k:ℝ) / 10^6

structure NominalRange (k : ℕ) (v : Vec 3) : Prop where
  lower : lowerAU k + 1/(2*10^9) ≤ len v
  upper : len v ≤ upperAU k - 1/(2*10^9)

variable {k : ℕ}
theorem NominalRange.near {v w : Vec 3} (p : NominalRange k v)
    (h : ‖w-v‖ ≤ 16/10^18) : lowerAU k < len w ∧ len w < upperAU k := by
  have lo := sublower (by decide : 3 ≤ 3) v (w-v)
  have hi := triangle v (w-v)
  rw [add_sub_cancel] at lo hi
  have d := len_le_norm (by decide : 3 ≤ 3) (w-v)
  constructor
  · linarith only [lo,p.lower,h]
  · linarith only [hi,p.upper,h,d]

structure InBands (q : Configuration 3) : Prop where
  solar : ∀ i, lowerAU i.val < len (q i) ∧ len (q i) < upperAU i.val
  pair : ∀ i j, i ≠ j → lowerAU (pairIndex i j) < len (q i - q j) ∧
    len (q i - q j) < upperAU (pairIndex i j)

/-- Position estimates on a nominal polynomial before adding the tracking error. -/
structure NominalBands (q : Configuration 3) : Prop where
  solar : ∀ i, NominalRange i.val (q i)
  pair : ∀ i j, i ≠ j → NominalRange (pairIndex i j) (q i - q j)

theorem NominalBands.near {p q : Configuration 3} (v : NominalBands p)
    (close : ‖q - p‖ < 8/10^18) : InBands q := by
  constructor
  · intro i
    exact (v.solar i).near ((norm_le_pi_norm (q-p) i).trans (by linarith only [close]))
  · intro i j ne
    apply (v.pair i j ne).near
    rw [sub_sub_sub_comm]
    exact (pair_norm (q-p) i j).trans (by linarith only [close])

end SS9.Bands
end
end
