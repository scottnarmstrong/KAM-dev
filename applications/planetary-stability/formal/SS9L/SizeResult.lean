/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.SizeShadow
public import SS9L.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Continuous bounds on nine instantaneous heliocentric semimajor axes

The data before and after the frame change are linked by the same
verified transformation as in the distance theorem.
-/
@[expose] public section
noncomputable section
namespace SS9L.Size
open SS9 SS9.Wide SS9.Coeff SS9.Data SS9.Bands SS9.Barycentric SS9.ExtendedAxis Set

def Detailed (x₀ : State 3) (T : ℝ) : Prop :=
  ∃ x : ℝ → Phase 9 3, x 0 = embed masses x₀ ∧
    Follows (absolute (32^2*kappa) masses) x 0 T ∧
    (∀ y, y 0 = embed masses x₀ → Follows (absolute (32^2*kappa) masses) y 0 T →
      EqOn x y (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, barycenter masses (x t).1 = 0 ∧ barycenter masses (x t).2 = 0 ∧
      Separated (relative (x t).1) ∧ InBands (relative (x t).1) ∧ Within (observe (x t))

theorem Detailed.motion {x₀ : State 3} {T : ℝ} (h : Detailed x₀ T) : Motion x₀ T := by
  obtain ⟨x,ini,ode,uniq,b⟩ := h
  refine ⟨x,ini,ode,uniq,?_⟩
  intro t ht
  obtain ⟨p,q,d,r,_⟩ := b t ht
  exact ⟨p,q,d,r⟩

theorem strengthen {x₀ : State 3} {T : ℝ} (h : Motion x₀ T)
    (improve : ∀ u : ℝ → State 3, Follows acceleration u 0 T →
      (∀ t ∈ Icc 0 T, InBands (u t).1) →
      rescale (1/32) u 0 = scale (1/32) x₀ →
      Follows (newton kappa masses) (rescale (1/32) u) 0 (32*T) →
      ∀ t ∈ Icc 0 T, Within (u t)) : Detailed x₀ T := by
  obtain ⟨x,ini,ode,uniq,safe⟩ := h
  have rel : Follows acceleration (fun t ↦ observe (x t)) 0 T :=
    map_orbit (relativeMap 3) (relative_law _ _) ode
  have d := rel.rescale (r := 1/32) (U := 32*T) (by norm_num) (by ring)
  change Follows (newton ((1/32)^2 * (32^2*kappa)) masses) _ _ _ at d
  rw [show (1/32)^2 * (32^2 * kappa) = kappa by ring] at d
  have a := improve _ rel (fun s hs ↦ (safe s hs).2.2.2)
    (by simp only [rescale,mul_zero,ini,observe_embed]) d
  refine ⟨x,ini,ode,uniq,?_⟩
  intro t ht
  obtain ⟨p,q,b,f⟩ := safe t ht
  exact ⟨p,q,b,f,a t ht⟩

variable {i j n m : ℕ} {u v w z : Node}

theorem Part.early (h : Part 0 j n v w) (cap : j ≤ 19200000) (x₀ : State 3)
    (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Detailed x₀ (j/128) := by
  obtain ⟨r,q,a⟩ := (h.path Bulk.correct).tape
  refine strengthen (h.slice.early Bulk.correct cap x₀ box) ?_
  intro x ode safe ini d t ht
  have finish : q.mesh.time n = 32 * (j/128) := by
    rw [q.end_time,Nat.sub_zero,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [← finish] at d
  have endtime : q.mesh.time n ≤ 32*150000 := by
    have H : (j:ℝ) ≤ 19200000 := by exact_mod_cast cap
    linarith only [finish,H]
  have shadow := Size.early q.leg (q.start_center (h.anchored rfl)) endtime box ini d
  exact axes q a ode safe shadow le_rfl (by linarith only [ht.1])
    (by linarith only [ht.2,finish]) ht.2

theorem Part.local_start (h : Part i j n v w) (cap : j-i ≤ 19200000) (x₀ : State 3)
    (box : ‖x₀ - localInitial v‖ ≤ 1/10^32) :
    Detailed x₀ ((↑(j-i):ℝ)/128) := by
  obtain ⟨r,q,a⟩ := (h.path Bulk.correct).tape
  refine strengthen (h.slice.from_checkpoint Bulk.correct cap x₀ box) ?_
  intro x ode safe ini d t ht
  have finish : q.mesh.time n = 32 * ((↑(j-i):ℝ)/128) := by
    rw [q.end_time,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [← finish] at d
  have endtime : q.mesh.time n ≤ 32*150000 := by
    have H := Nat.cast_le (α := ℝ) |>.mpr cap
    push_cast at H
    linarith only [finish,H]
  have center : ‖readPoint v.point - (q.mesh.node 0).center‖ ≤ stateUnit := by
    rw [q.center_at (Nat.zero_le _),q.first]
    norm_num [stateUnit]
  have entry : ‖scale (1/32) x₀ - readPoint v.point‖ ≤ 1/10^32 := by
    have H := (scale_shrinks x₀ _).trans box
    rw [show scale (1/32) (localInitial v) = readPoint v.point by
      simp [localInitial,scale,smul_smul]] at H
    exact H
  have shadow := short q.leg endtime center entry ini d
  exact axes q a ode safe shadow le_rfl (by linarith only [ht.1])
    (by linarith only [ht.2,finish]) ht.2

theorem Part.later (h : Part 0 19200000 n u v) (g : Part 19200000 j m w z)
    (matchFrames : Interface u v w) (cap : j ≤ 128000000) (x₀ : State 3)
    (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Detailed x₀ (j/128) := by
  obtain ⟨r,q,a⟩ := (h.path Bulk.correct).tape
  obtain ⟨s,b,c⟩ := (g.path Bulk.correct).tape
  refine strengthen (h.slice.later g.slice Bulk.correct matchFrames cap x₀ box) ?_
  intro x ode safe ini d t ht
  have date : q.mesh.time n = 32 * 150000 := by rw [q.end_time]; norm_num
  have finish : q.mesh.time n + b.mesh.time m = 32 * (j/128) := by
    rw [date,b.end_time,Nat.cast_mul,Nat.cast_sub g.dates.le,Nat.cast_ofNat,Nat.cast_ofNat]
    ring
  have endtime : b.mesh.time m ≤ 32*850000 := by
    have H : (j:ℝ) ≤ 128000000 := by exact_mod_cast cap
    linarith only [finish,date,H]
  rw [← finish] at d
  obtain ⟨l,r'⟩ := late q.leg b.leg (q.start_center (h.anchored rfl)) date
    (matchFrames.attach q b) endtime box ini d
  rcases le_total (32*t) (q.mesh.time n) with e | e
  · exact axes q a ode safe l le_rfl (by linarith only [ht.1]) (by simpa only [zero_add]) ht.2
  · exact axes b c ode safe r' (q.leg.checked.nonneg le_rfl) e
      (by linarith only [finish,ht.2]) ht.2

theorem million (h : Part 0 19200000 n u v) (g : Part 19200000 128000000 m w z)
    (matchFrames : Interface u v w) : Detailed initial 1000000 := by
  have a := h.later g matchFrames (by decide) initial (by simp)
  norm_num at a
  exact a

end SS9L.Size
end
end
