/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shear.Response
public import SJSUFull.Shear.Limitation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
The scale direction alone imposes a linear lower bound on transport
over a long orbit. Apply it in both time directions at every pair.
-/

public section
noncomputable section
namespace SJSUShear
open SJSUAnalysis SJSUBasis.Radius Set

variable {d : ℕ} {a b s t κ L : ℝ} {c : Fin 3 → ℝ} {x : ℝ → State d}

/-- Physical coordinates in AU and AU/year, with componentwise maximum norm. -/
structure Window (z : State d) : Prop where
  position : ‖z.1‖ ≤ 21
  slow : ‖z.2‖ ≤ 42
  fast : 9/5 ≤ ‖z.2‖

theorem Window.initialBound {z : State d} (h : Window z) : ‖initial z‖ ≤ 42 := by
  rw [initial,Prod.norm_def]
  apply max_le
  · simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [h.position]
  · simpa only [norm_neg] using h.slow

theorem Window.responseBound (h : Window (x t)) (s : ℝ) :
    3*|t-s| * (9/5) - 42 ≤ ‖response x s t‖ := by
  have he := norm_sub_norm_le ((-3*(t-s)) • (x t).2) (-((2:ℝ) • (x t).1))
  rw [sub_neg_eq_add,norm_neg,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 3),
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  have hv := mul_le_mul_of_nonneg_left h.fast (by positivity : 0 ≤ 3*|t-s|)
  exact le_trans (by linarith [h.position]) he

/-- A bound on the derivative of an exact position map. -/
@[expose] def Transfer (κ : ℝ) (c : Fin 3 → ℝ) (x : ℝ → State d) (a b s t L : ℝ) :=
  ∃ (Φ : State d → Configuration d) (D : State d →L[ℝ] Configuration d),
    Endpoint κ c a b s t Φ ∧ HasFDerivAt Φ D (x s) ∧ ‖D‖ ≤ L

theorem growth (h : Orbit κ c x a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (start : Window (x s)) (finish : Window (x t)) (bound : Transfer κ c x a b s t L)
    (long : 280 ≤ |t-s|) : |t-s|/8 ≤ L := by
  obtain ⟨Φ,D,flow,der,hd⟩ := bound
  have hu := D.le_opNorm (initial (x s))
  rw [scaled_response h hs ht flow der] at hu
  have h1 := mul_le_mul hd start.initialBound (norm_nonneg _) ((norm_nonneg D).trans hd)
  linarith [finish.responseBound s]

@[expose] def time (k : ℕ) := (k:ℝ)/4

variable {T : ℕ} {f : ℕ → ℕ → ℝ} {p : Trial} {ρ : ℝ}

@[expose] def Controls (κ : ℝ) (c : Fin 3 → ℝ) (x : ℝ → State d) (T : ℕ)
    (f : ℕ → ℕ → ℝ) :=
  ∀ i ≤ 4*T, ∀ j ≤ 4*T, Transfer κ c x 0 T (time j) (time i) (f i j)

theorem time_mem {k : ℕ} (hk : k ≤ 4*T) : time k ∈ Icc (0:ℝ) T := by
  have h : (k:ℝ) ≤ 4*T := by exact_mod_cast hk
  unfold time
  exact ⟨by positivity,by linarith⟩

theorem controls_growth (h : Orbit κ c x 0 T) (w : ∀ t ∈ Icc (0:ℝ) T, Window (x t))
    (hf : Controls κ c x T f) : Growth f T := by
  intro i hi j hj long
  have he : |time i-time j| = |(i:ℝ)-j|/4 := by
    rw [time,time,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have g := growth h (time_mem hj) (time_mem hi) (w _ (time_mem hj)) (w _ (time_mem hi))
    (hf i hi j hj) (by linarith)
  linarith

theorem restriction (ht : 2000 ≤ T) (h : Orbit κ c x 0 T)
    (w : ∀ t ∈ Icc (0:ℝ) T, Window (x t)) (hf : Controls κ c x T f)
    (fits : Fits f p T) (adm : Progress p T ρ) : ρ < 400/(T:ℝ)^3 :=
  limitation ht adm fits (controls_growth h w hf)

end SJSUShear
end
