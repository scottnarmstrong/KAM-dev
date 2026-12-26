/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.ColumnRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# What retuning the scalar comparison alone can buy

This obstruction is conditional on the specified uniform norm recipe.
It is not a statement about instability of a single solution. The proof
sums the cost inequalities on the allowed quarter ticks by induction.
-/
@[expose] public section
noncomputable section
namespace SS9Wide.Limit
open SS9 SS9.Million Set

def tick (k : ℕ) : ℝ := k/4

theorem tick_step (k : ℕ) : tick (k+1) = tick k + 1/4 := by
  unfold tick
  push_cast
  ring

theorem tick_pos (k : ℕ) : 0 ≤ tick k := by unfold tick; positivity

theorem floor_cost {r S : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ S) :
    312000000000 * r^2 ≤ sumCost r S := by
  norm_num [sumCost,charge,columnError,tightReach,Budget.resize,budget,Budget.joinError,
    stateUnit,matrixUnit]
  linarith only [sq_nonneg r,hr,hs]

variable {r : ℝ → ℝ} {S T : ℝ}

theorem floor_growth (ok : SumRate r T S) (hs : 0 ≤ S) {k : ℕ} (ht : tick k ≤ T) :
    r 0 + tick k * sumCost (r 0) S ≤ r (tick k) := by
  induction k with
  | zero => simp [tick]
  | succ k ih =>
    rw [tick_step] at ht ⊢
    have old := ih ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/4)).trans ht)
    have h₀ := (ok.range _ ⟨le_rfl,(tick_pos (k+1)).trans (by rwa [tick_step])⟩).1
    have pos := mul_nonneg (tick_pos k)
      ((mul_nonneg (by norm_num) (sq_nonneg _)).trans (floor_cost h₀ hs))
    have fall : r 0 ≤ r (tick k) := by linarith only [old,pos]
    have grow := sumCost_mono h₀ fall
      (show S ≤ 54 * (r (tick k) - r 0) + S by linarith only [fall])
    have pay := ok.pay _ _ (tick_pos k) ht ⟨by norm_num,le_rfl⟩
    linarith only [old,grow,pay]

theorem decrease {x y : ℝ} (pos : 0 < x) (cap : x ≤ ceiling)
    (hy : x + 78000000000*x^2 ≤ y) :
    1/y + 77999900000 ≤ 1/x := by
  have hp : 0 < x + 78000000000*x^2 := by positivity
  have eq : 1/x - 1/(x+78000000000*x^2) = 78000000000/(1+78000000000*x) := by
    field_simp
    ring
  have cost : 77999900000 ≤ 78000000000/(1+78000000000*x) := by
    rw [le_div_iff₀ (by positivity)]
    unfold ceiling at cap
    linarith only [cap]
  linarith only [one_div_le_one_div_of_le hp hy,eq,cost]

theorem reciprocal (ok : SumRate r T S) (hs : 0 ≤ S) (h₀ : 0 < r 0)
    {k : ℕ} (ht : tick k ≤ T) :
    1/r (tick k) + (k:ℝ)*77999900000 ≤ 1/r 0 := by
  induction k with
  | zero => simp [tick]
  | succ k ih =>
    rw [tick_step] at ht ⊢
    have old : tick k ≤ T :=
      (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/4)).trans ht
    have bounds := ok.range _ ⟨tick_pos k,old⟩
    have cost := floor_growth ok hs old
    have pos := mul_nonneg (tick_pos k)
      ((mul_nonneg (by norm_num) (sq_nonneg _)).trans (floor_cost h₀.le hs))
    have fall : r 0 ≤ r (tick k) := by linarith only [cost,pos]
    have amt : 0 ≤ 54 * (r (tick k) - r 0) + S := by linarith only [fall,hs]
    have pay := ok.pay _ _ (tick_pos k) ht ⟨by norm_num,le_rfl⟩
    have low := floor_cost bounds.1 amt
    have sub : r (tick k) + 78000000000*r (tick k)^2 ≤ r (tick k+1/4) := by
      linarith only [low,pay]
    have step := decrease (h₀.trans_le fall) bounds.2 sub
    push_cast
    linarith only [step,ih old]

theorem terminal (ok : SumRate r lateTime S) (hs : 0 ≤ S) :
    r 0 < 1116/10^22 := by
  by_contra! h
  have hp : 0 < r 0 := lt_of_lt_of_le (by norm_num) h
  have time : tick 108800000 = lateTime := by norm_num [tick,lateTime]
  have pay := reciprocal ok hs hp time.le
  have growth := floor_growth ok hs time.le
  have cost := mul_nonneg (tick_pos 108800000)
    ((mul_nonneg (by norm_num) (sq_nonneg _)).trans (floor_cost hp.le hs))
  have pos : 0 < r (tick 108800000) := by linarith only [growth,cost,hp]
  have top := (ok.range _ ⟨tick_pos _,time.le⟩).2
  have h₁ := one_div_le_one_div_of_le pos top
  have h₂ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1116/10^22) h
  norm_num [ceiling] at h₁ h₂ pay
  linarith only [h₁,h₂,pay]

/-- Every pair of time envelopes that charges both uniform maps, the
stored column bounds and the same join inequality has this limitation. -/
theorem uniform_ceiling {ρ A B : ℝ} {p q : ℝ → ℝ}
    (early : SumRate p earlyTime A) (late : SumRate q lateTime B)
    (initial : 17490471*ρ ≤ p 0) (columns : 50362116*ρ ≤ A) (nonneg : 0 ≤ B)
    (join : 171654111*ρ + 467*(p earlyTime - p 0) ≤ q 0) :
    ρ < 354/10^30 := by
  by_contra! h
  have cap := terminal late nonneg
  have time : tick 19200000 = earlyTime := by norm_num [tick,earlyTime]
  have growth := floor_growth early (by linarith only [columns,h]) time.le
  rw [time] at growth
  have cmp := sumCost_mono
    (by norm_num : (0:ℝ) ≤ 17490471*(354/10^30))
    (show 17490471*(354/10^30) ≤ p 0 by linarith only [initial,h])
    (show 50362116*(354/10^30) ≤ A by linarith only [columns,h])
  have low : 2270/10^32 ≤ sumCost (17490471*(354/10^30)) (50362116*(354/10^30)) := by
    norm_num [sumCost,charge,columnError,tightReach,Budget.resize,budget,Budget.joinError,
      stateUnit,matrixUnit]
  unfold earlyTime at join growth
  linarith only [h,cap,growth,join,low,cmp]

end SS9Wide.Limit
end
end
