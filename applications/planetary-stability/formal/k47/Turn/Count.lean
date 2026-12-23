/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Turn.Crossings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Transferring the four integer counts to exact motion
-/
@[expose] public section
noncomputable section
namespace K47N.Turn
open K47 K47.Coeff K47.Packed K47.Log K47.Log.Binary Set

theorem count_steps {n : ℕ} (f : ℝ → Point4) (s : ℕ → ℝ) (g : ℕ → ℕ)
    (pos : 0 < n) (mono : ∀ a b, a ≤ b → b ≤ n → s a ≤ s b)
    (part : ∀ a < n, Crossings f (s a) (s (a+1)) (g a)) :
    Crossings f (s 0) (s n) (∑ a ∈ Finset.range n, g a) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases singular : n = 0
    · subst n
      simpa using part 0 (by omega)
    rw [Finset.sum_range_succ]
    have l := ih (by omega) (fun a b ha hb ↦ mono a b ha (by omega))
      (fun a ha ↦ part a (by omega))
    exact l.join (part n (by omega)) (mono _ _ (by omega) (by omega)) (mono _ _ (by omega) le_rfl)

variable {r : Tape} {n d : ℕ} {k : Tally} {x : ℝ → State 3} {T : ℝ}

/-- Per orbit the set of real crossings has cardinality given by the
integer calculation. Dates used internally are in 1/256 Julian years. -/
def Observed (x : ℝ → State 3) (T : ℝ) (k : Tally) : Prop :=
  ∀ i : Fin 4, Crossings (fun t ↦ xy i (rescale (1/256) x t)) 0 (256*T) (k.get i)

theorem count_all (good : r.Good n d) (mk : Marked r n k)
    (endtime : good.trace_test.mesh.time n = 256*T)
    (ode : Follows acceleration x 0 T)
    (loc : ∀ t ∈ Icc 0 T, InBands (x t).1)
    (vertex : ∀ j ≤ n, ‖scale (1/256) (x (good.trace_test.mesh.time j/256)) -
      (good.trace_test.mesh.node j).center‖ ≤ runBudget.B * runBudget.R) :
    Observed x T k := by
  let z := rescale (1/256) x
  have dy : Follows (newton Data.kappa Data.masses) z 0 (256*T) := by
    unfold acceleration at ode
    have H := ode.rescale (r := 1/256) (U := 256*T) (by norm_num) (by ring)
    rw [show (1/256:ℝ)^2 * (256^2*Data.kappa) = Data.kappa by ring] at H
    exact H
  have ranges : ∀ t ∈ Icc 0 (256*T), InBands (z t).1 := by
    intro t ht
    exact loc ((1/256)*t) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  let m := good.trace_test.mesh
  have checked := good.trace_test.checked admissible Binary.valid
  have last : m.time n = 256*T := endtime
  have first : m.time 0 = 0 := checked.start
  intro i
  have smooth := physical_smooth dy ranges i
  have approx (j : ℕ) (hj : j ≤ n) :
      Accurate (xy i (z (m.time j))) (sample (r.node j) i) := by
    apply accurate
    have H := vertex j hj
    rw [good.trace_test.node_at hj] at H
    unfold z rescale
    rw [show 1/256 * m.time j = m.time j/256 by ring]
    exact H.trans (by norm_num [runBudget])
  have part (a : ℕ) (ha : a < n) :
      Crossings (fun t ↦ xy i (z t)) (m.time a) (m.time (a+1))
        (hit (r.node a) (r.node (a+1)) i.val) := by
    rw [← mark_sample]
    apply Step.exactly (i := i) (T := 256*T)
    have dur := (checked.checks a ha).duration
    change 1/8 ≤ m.time (a+1)-m.time a ∧ m.time (a+1)-m.time a ≤ 1/4 at dur
    refine ⟨smooth,?_,by linarith only [dur.1],by linarith only [dur.2],
      Turn.valid (mk.nodes a ha.le i),Turn.valid (mk.nodes (a+1) ha i),
      approx a ha.le,approx (a+1) ha⟩
    exact Icc_subset_Icc (checked.nonneg ha.le) ((checked.mono ha le_rfl).trans_eq last)
  have joined := count_steps (fun t ↦ xy i (z t)) m.time
    (fun a ↦ hit (r.node a) (r.node (a+1)) i.val) good.positive
    (fun _ _ h₁ h₂ ↦ checked.mono h₁ h₂) part
  rw [first,last,mk.total i] at joined
  exact joined

end K47N.Turn
end
end
