/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Envelope
public import SS9Wide.Entry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A wider input with the same ten-body output and the same two tapes

The proof consumes precisely the two part theorems and their original
interface. In particular it uses the stored semimajor-axis checks.
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 SS9.Data SS9.Million SS9.Bands SS9L SS9L.Size Set

abbrev earlyTime : ℝ := 32*150000
abbrev lateTime : ℝ := 32*850000

structure Plan (p q : ℝ → ℝ) (a b : ℝ) : Prop where
  early : Envelope p earlyTime
  late : Envelope q lateTime
  start : entry a ≤ p 0
  join : handoff a b (p earlyTime - p 0) ≤ q 0

structure Route (m n : PathMesh) (M N : ℕ) (x₀ : State 3) (p q : ℝ → ℝ) : Prop where
  start : ‖(m.node 0).coeff (scale (1/32) x₀)‖ ≤ p 0
  early : Sweep m M (scale (1/32) x₀) p
  switch : ∀ y, ‖(m.node M).coeff y - (m.node 0).coeff (scale (1/32) x₀)‖ ≤
    p earlyTime - p 0 → ‖(n.node 0).coeff y‖ ≤ q 0 ∧ Sweep n N y q

def Ready (p q : ℝ → ℝ) (x₀ : State 3) : Prop :=
  ∀ {u v w z : SS9.Wide.Node} {r s : SS9.Wide.Tape} {M N t j : ℕ}
    (l : Section u v M t r) (k : Section w z N j s),
    (l.mesh.node 0).center = stored → l.mesh.time M = earlyTime →
    Join.Attached Join.Later.data (l.mesh.node 0) (l.mesh.node M) (k.mesh.node 0) →
    k.mesh.time N = lateTime → Route l.mesh k.mesh M N x₀ p q

theorem Plan.ready {x₀ : State 3} {p q : ℝ → ℝ} {a b : ℝ}
    (plan : Plan p q a b) (win : Window x₀ a b) : Ready p q x₀ := by
  intro u v w z r s M N t j l k start date att endtime
  have inv := (l.leg.checked.bounded (Nat.zero_le _)).backward
  refine ⟨(opening att win start inv).trans plan.start,
    plan.early.sweep l.leg date.le _,?_⟩
  intro y inc
  have back (w : State 3) : ‖(k.mesh.node 0).frame.symm w‖ ≤ 2000000000 * ‖w‖ :=
    ((k.leg.checked.bounded (Nat.zero_le _)).backward _).trans
      (mul_le_mul_of_nonneg_right (by norm_num [budget]) (norm_nonneg _))
  exact ⟨(crossing att win start inv back inc).trans plan.join,
    plan.late.sweep k.leg endtime.le _⟩

namespace Route
variable {m n : PathMesh} {M N : ℕ} {W : Configuration 3 → Prop} {x₀ : State 3}
    {p q : ℝ → ℝ}
variable (plan : Route m n M N x₀ p q) (leg : Leg m M W) (more : Leg n N W)
    (date : m.time M = earlyTime) (endtime : n.time N = lateTime)
include plan leg date

theorem changed {x : ℝ → State 3} (hx : x 0 = scale (1/32) x₀)
    (dx : Follows Grav x 0 (m.time M)) :
    ‖(n.node 0).coeff (x (m.time M))‖ ≤ q 0 ∧ Sweep n N (x (m.time M)) q := by
  have inc := plan.early.drift leg plan.start le_rfl hx dx
  exact plan.switch _ (inc.trans (by rw [date]))

include more endtime

theorem travel : Stable W x₀ 1000000 := by
  have init := plan.start
  obtain ⟨x,hx,dx,ux⟩ := plan.early.exists_unique leg init le_rfl
  obtain ⟨ent,late⟩ := plan.changed leg date hx dx
  obtain ⟨y,hy,dy,uy⟩ := late.exists_unique more ent le_rfl
  have cx := (plan.early.cover leg init hx dx).1
  have cy := (late.cover more ent hy dy).1
  obtain ⟨z,hz,dz,uz,l,r⟩ := joined (leg.checked.nonneg (le_refl M))
    (more.checked.nonneg (le_refl N)) hx dx ux hy dy uy
  have ok (t : ℝ) (ht : t ∈ Icc 0 (m.time M + n.time N)) :
      Separated (z t).1 ∧ W (z t).1 := by
    rcases le_total t (m.time M) with left | right
    · rw [l ⟨ht.1,left⟩]
      exact cx _ ⟨ht.1,left⟩
    · rw [r ⟨right,ht.2⟩]
      exact cy _ ⟨sub_nonneg.mpr right,sub_le_iff_le_add'.mpr ht.2⟩
  have fin : m.time M + n.time N = 32*1000000 := by
    rw [date,endtime]
    norm_num [earlyTime,lateTime]
  exact physical fin hz dz uz (fun t ht ↦ (ok t ht).1) (fun t ht ↦ (ok t ht).2)

omit endtime in
theorem shadows {x : ℝ → State 3} (ini : x 0 = scale (1/32) x₀)
    (dx : Follows Grav x 0 (m.time M + n.time N)) :
    Shadow m M x 0 ∧ Shadow n N x (m.time M) := by
  have split := dx.last (leg.checked.nonneg (le_refl M))
  have prefixOde := dx.restrict (le_add_of_nonneg_right (more.checked.nonneg (le_refl N)))
  have init := plan.start
  obtain ⟨ent,late⟩ := plan.changed leg date ini prefixOde
  exact ⟨(plan.early.cover leg init ini prefixOde).2,
    fun i hi ↦ by
      have c := (late.cover more ent split.1 split.2).2 i hi
      rwa [zero_add] at c⟩

end Route

variable {m n : ℕ} {u v w z : SS9.Wide.Node} {p q : ℝ → ℝ} {a b : ℝ}

theorem Ready.million {x₀ : State 3} (plan : Ready p q x₀) (h : Part 0 19200000 n u v)
    (g : Part 19200000 128000000 m w z) (matchFrames : Interface u v w) :
    Detailed x₀ 1000000 := by
  obtain ⟨r,l,A⟩ := (h.path Bulk.correct).tape
  obtain ⟨s,k,B⟩ := (g.path Bulk.correct).tape
  have date : l.mesh.time n = earlyTime := by rw [l.end_time]; norm_num [earlyTime]
  have finish : k.mesh.time m = lateTime := by rw [k.end_time]; norm_num [lateTime]
  have endtime : l.mesh.time n + k.mesh.time m = 32 * 1000000 := by
    rw [date,finish]
    norm_num [earlyTime,lateTime]
  have start := l.start_center (h.anchored rfl)
  have link := matchFrames.attach l k
  have route := plan l k start date link finish
  refine strengthen (route.travel l.leg k.leg date finish) ?_
  intro x ode safe ini d t ht
  rw [← endtime] at d
  obtain ⟨e,f⟩ := route.shadows l.leg k.leg date ini d
  rcases le_total (32*t) (l.mesh.time n) with small | large
  · exact axes l A ode safe e le_rfl (by linarith only [ht.1]) (by simpa only [zero_add]) ht.2
  · exact axes k B ode safe f (l.leg.checked.nonneg le_rfl) large
      (by linarith only [endtime,ht.2]) ht.2

theorem Plan.million (plan : Plan p q a b) (h : Part 0 19200000 n u v)
    (g : Part 19200000 128000000 m w z) (matchFrames : Interface u v w)
    {x₀ : State 3} (win : Window x₀ a b) : Detailed x₀ 1000000 := by
  exact Ready.million (plan.ready win) h g matchFrames

end SS9Wide
end
end
