/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47.TenBody
public import K47.LogOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Separation and radial bounds for the physical trajectory
-/
@[expose] public section
noncomputable section
namespace K47.Log
open Coeff Edge Set Barycentric

def pairIndex (i j : Fin 4) : ℕ :=
  let a := min i.val j.val
  let b := max i.val j.val
  4 + a * (7-a) / 2 + (b-a-1)

def lowerAU (k : ℕ) : ℝ := (low k:ℝ) / 10^6
def upperAU (k : ℕ) : ℝ := (high k:ℝ) / 10^6

structure NominalRange (k : ℕ) (v : Vec 3) : Prop where
  lower : lowerAU k + 1/(2*10^9) ≤ len v
  upper : len v ≤ upperAU k - 1/(2*10^9)

variable {k : ℕ}
theorem NominalRange.near {v w : Vec 3} (p : NominalRange k v)
    (h : ‖w-v‖ ≤ 16/10^12) : lowerAU k < len w ∧ len w < upperAU k := by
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
    (close : ‖q - p‖ < 8/10^12) : InBands q := by
  constructor
  · intro i
    exact (v.solar i).near ((norm_le_pi_norm (q-p) i).trans (by linarith only [close]))
  · intro i j ne
    apply (v.pair i j ne).near
    rw [sub_sub_sub_comm]
    exact (pair_norm (q-p) i j).trans (by linarith only [close])


namespace Binary

def directLimits : Limits :=
  ⟨5/10^38,5/10^35,7/10^20,7/10^17,1/10^37,2/10^18,300/100,15000000⟩

def runBudget : Budget := ⟨300/100,15000000,2/10^35,3/10^14,2/10^17⟩

theorem admissible : runBudget.Admissible := by
  constructor <;> norm_num [runBudget,stateUnit,Budget.reach]

theorem valid : directLimits.Valid runBudget := by
  constructor <;> norm_num [runBudget,directLimits]

theorem capacity :
    runBudget.C * (1/10^24 + stateUnit) + (256*250) * runBudget.rate ≤ runBudget.R := by
  norm_num [runBudget,Budget.rate,Budget.forcing,Budget.joinError,Budget.reach,
    stateUnit,matrixUnit]

end Binary
end K47.Log
end
end
