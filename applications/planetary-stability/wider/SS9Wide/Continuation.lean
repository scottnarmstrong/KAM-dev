/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Reduction to bounds on observable quantities along partial solutions

It suffices to establish the three orbital-element tests at the end of
each safe prefix. Neither a full-length solution nor a bound on the
difference between two phase-space trajectories is a hypothesis.
-/
@[expose] public section
noncomputable section
namespace SS9Wide.Elements
open SS9 SS9.Data SS9.Bands SS9.ExtendedAxis SS9L Set

structure Prefix (x₀ : State 3) (z : ℝ → State 3) (t : ℝ) : Prop where
  start : z 0 = x₀
  ode : Follows acceleration z 0 t
  bound : ∀ s ∈ Icc 0 t, Safe (z s)

variable {T t : ℝ} {x₀ : State 3} {z : ℝ → State 3}

theorem Prefix.restrict (h : Prefix x₀ z T) (lt : t ≤ T) : Prefix x₀ z t :=
  ⟨h.start,h.ode.restrict lt,fun _ hs ↦ h.bound _ (Icc_subset_Icc_right lt hs)⟩

theorem Prefix.extend (h : Prefix x₀ z t) (hn : 0 ≤ t) (g : Guard (z t)) :
    ∃ y, Prefix x₀ y (t+duration) := by
  obtain ⟨v,hv,region⟩ := g.extend
  let y (s : ℝ) := v (s-t)
  have joined : z t = y t := by simp [y,hv.1]
  have fin : t ≤ t+duration := le_add_of_nonneg_right (by norm_num [duration])
  refine ⟨glue t z y,(glue_left _ _ _ hn).trans h.start,
    h.ode.glue (hv.translate t) hn fin joined,?_⟩
  intro s hs
  rcases le_total s t with le | le
  · rw [glue_left _ _ _ le]
    exact h.bound s ⟨hs.1,le⟩
  · rw [glue_right joined le]
    exact region _ ⟨sub_nonneg.mpr le,sub_le_iff_le_add'.mpr hs.2⟩

/-- All the dynamical estimates still required after the initial check. -/
def Control (x₀ : State 3) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ z, Prefix x₀ z t → Guard (z t)

theorem reach (h : Safe x₀) (d : Control x₀ T) (ht : 0 ≤ T) :
    ∃ y, Prefix x₀ y T := by
  have step (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 T) (cap : s ≤ n * duration) :
      ∃ y, Prefix x₀ y s := by
    induction n generalizing s with
    | zero =>
      have e : s = 0 := by simpa only [Nat.cast_zero,zero_mul] using
        (le_antisymm cap (by simpa using hs.1))
      subst s
      obtain ⟨x,ini,ode⟩ := base_curve acceleration x₀
      refine ⟨x,ini,ode,?_⟩
      intro r hr
      rwa [le_antisymm hr.2 hr.1,ini]
    | succ n ih =>
      let u := min s (n*duration)
      have hu : u ∈ Icc 0 T :=
        ⟨le_min hs.1 (mul_nonneg (Nat.cast_nonneg _) (by norm_num [duration])),
         (min_le_left _ _).trans hs.2⟩
      obtain ⟨x,p⟩ := ih hu (min_le_right _ _)
      obtain ⟨y,r⟩ := p.extend hu.1 (d u hu x p)
      have s₁ : s ≤ u+duration := by
        unfold u
        rw [← min_add_add_right]
        have pos : 0 ≤ duration := by norm_num [duration]
        push_cast at cap
        exact le_min (le_add_of_nonneg_right pos) (by linarith only [cap])
      exact ⟨y,r.restrict s₁⟩
  obtain ⟨n,c⟩ := exists_nat_gt (T/duration)
  exact step n ⟨ht,le_rfl⟩ ((div_lt_iff₀ (by norm_num [duration] : 0 < duration)).mp c).le

theorem detailed (h : Safe x₀) (d : Control x₀ T) (ht : 0 ≤ T) :
    Size.Detailed x₀ T := by
  obtain ⟨x,p⟩ := reach h d ht
  have guards (t : ℝ) (hc : t ∈ Icc 0 T) : Guard (x t) :=
    d t hc x (p.restrict hc.2)
  rw [← p.start]
  exact detailed_of_relative p.ode (fun t hc ↦ (p.bound t hc).1)
    (fun t hc ↦ (guards t hc).bands) (fun t hc ↦ (guards t hc).within)

end SS9Wide.Elements
end
end
