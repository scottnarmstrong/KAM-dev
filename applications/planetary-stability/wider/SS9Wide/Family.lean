/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Slack
public import SS9Wide.Independent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An exact two-parameter family of correlated initial data

All conclusions still refer to the unscaled physical distances, the
original nine reference axes and one million Julian years.
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 SS9.Data SS9.Bands SS9.Barycentric SS9L SS9L.Size Set

variable {m n : ℕ} {u v w z : SS9.Wide.Node} {p q : ℝ → ℝ} {a b : ℝ}
    {x₀ : State 3} {s τ : ℝ}

theorem Ready.orbit (plan : Ready p q x₀) (h : Part 0 19200000 n u v)
    (g : Part 19200000 128000000 m w z) (matchFrames : Interface u v w)
    :
    ∃ x : ℝ → State 3, x 0 = x₀ ∧ Orbit x 1000000 := by
  obtain ⟨r,l,A⟩ := (h.path Bulk.correct).tape
  obtain ⟨j,k,B⟩ := (g.path Bulk.correct).tape
  have date : l.mesh.time n = earlyTime := by rw [l.end_time]; norm_num [earlyTime]
  have finish : k.mesh.time m = lateTime := by rw [k.end_time]; norm_num [lateTime]
  have endtime : l.mesh.time n + k.mesh.time m = 32 * 1000000 := by
    rw [date,finish]
    norm_num [earlyTime,lateTime]
  have start := l.start_center (h.anchored rfl)
  have link := matchFrames.attach l k
  have route := plan l k start date link finish
  obtain ⟨y,hy,dy,_,rest⟩ := route.travel (leg_room l) (leg_room k) date finish
  let x := fun t ↦ observe (y t)
  have hx : x 0 = x₀ := (congrArg observe hy).trans (observe_embed _ _)
  have ode : Follows acceleration x 0 1000000 :=
    map_orbit (relativeMap 3) (relative_law _ _) dy
  have room (t : ℝ) (ht : t ∈ Icc 0 1000000) : Room (x t).1 := (rest t ht).2.2.2
  have safe (t : ℝ) (ht : t ∈ Icc 0 1000000) := (room t ht).base
  refine ⟨x,hx,ode,fun t ht ↦ (rest t ht).2.2.1,room,?_⟩
  have ini : rescale (1/32) x 0 = scale (1/32) x₀ := by simp only [rescale,mul_zero,hx]
  have d := ode.rescale (r := 1/32) (U := 32*1000000) (by norm_num) (by ring)
  change Follows (newton ((1/32)^2 * (32^2*kappa)) masses) _ _ _ at d
  rw [show (1/32)^2 * (32^2*kappa) = kappa by ring,← endtime] at d
  obtain ⟨e,f⟩ := route.shadows l.leg k.leg date ini d
  intro t ht
  rcases le_total (32*t) (l.mesh.time n) with small | large
  · exact room_axes l A ode safe e le_rfl (by linarith only [ht.1])
      (by simpa only [zero_add]) ht.2
  · exact room_axes k B ode safe f (l.leg.checked.nonneg le_rfl) large
      (by linarith only [endtime,ht.2]) ht.2

theorem Plan.orbit (plan : Plan p q a b) (h : Part 0 19200000 n u v)
    (g : Part 19200000 128000000 m w z) (matchFrames : Interface u v w)
    (win : Window x₀ a b) :
    ∃ x : ℝ → State 3, x 0 = x₀ ∧ Orbit x 1000000 :=
  Ready.orbit (plan.ready win) h g matchFrames

def stretch : ℝ := 1 + 28/10^13

theorem steady (hs : s ∈ Icc 1 stretch) : Allowed s 0 1000000 := by
  have lo : 0 < s := zero_lt_one.trans_le hs.1
  refine ⟨hs.1,(pow_le_pow_left₀ lo.le hs.2 2).trans (by norm_num [stretch,scaleCap]),
    le_rfl,?_⟩
  have cap : (s⁻¹)^3 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr lo.le) (inv_le_one_of_one_le₀ hs.1)
  unfold clock
  rw [zero_add]
  exact mul_le_of_le_one_left (by norm_num) cap

theorem delayed (ht : τ ∈ Icc 0 (260/31557600)) : Allowed stretch τ 1000000 := by
  refine ⟨by norm_num [stretch],by norm_num [stretch,scaleCap],ht.1,?_⟩
  unfold clock
  exact (add_le_add_left ht.2 _).trans (by norm_num [stretch])

variable (h : Part 0 19200000 n u v) (g : Part 19200000 128000000 m w z)
    (matchFrames : Interface u v w)

include h g matchFrames

theorem family (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 106/10^30) :
    ∃ x : ℝ → State 3, x 0 = x₀ ∧ Follows acceleration x 0 1000000 ∧
      (∀ y, y 0 = x₀ → Follows acceleration y 0 1000000 → EqOn x y (Icc 0 1000000)) ∧
      ∀ s τ, Allowed s τ 1000000 → Detailed (dilate s (x τ)) 1000000 := by
  obtain ⟨x,hx,r⟩ := Tight.ok.orbit h g matchFrames (uniform_window box)
  exact ⟨x,hx,r.ode,fun _ hy dy ↦ unique_separated r.ode dy (hy.trans hx.symm) r.sep,
    fun _ _ ht ↦ r.similar ht⟩

theorem dilated (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 106/10^30)
    (hs : s ∈ Icc 1 stretch) : Detailed (dilate s x₀) 1000000 := by
  obtain ⟨x,hx,_,_,all⟩ := family h g matchFrames x₀ box
  have out := all s 0 (steady hs)
  rwa [hx] at out

theorem shifted (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 106/10^30)
    (ht : τ ∈ Icc 0 (260/31557600)) {y : ℝ → State 3}
    (ini : y 0 = x₀) (dy : Follows acceleration y 0 1000000) :
    Detailed (dilate stretch (y τ)) 1000000 := by
  obtain ⟨x,_,_,un,all⟩ := family h g matchFrames x₀ box
  rw [← un y ini dy (show τ ∈ Icc (0:ℝ) 1000000 from ⟨ht.1,ht.2.trans (by norm_num)⟩)]
  exact all stretch τ (delayed ht)

end SS9Wide
end
end
