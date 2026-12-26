/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Similarity
public import SS9Wide.Plan
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Retaining quantitative margins in the original measurement tests

The nominal distance tests have 5 × 10⁻¹⁰ AU of room. The energy tests
bound the scaled reciprocal axis to two percent at the left endpoint.
We retain what remains of these margins over the full real interval.
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 SS9.Edge SS9.Data SS9.Bands SS9.Million SS9.ExtendedAxis SS9L SS9L.Size Set

theorem upper_cap (k : ℕ) : upperAU k ≤ 86 := by
  have hh : high k ≤ 86000000 := by
    unfold high
    split <;> norm_num
  have hl : (high k:ℝ) ≤ 86000000 := by exact_mod_cast hh
  unfold upperAU
  linarith only [hl]

theorem near_room {k : ℕ} {v w : Vec 3} (p : NominalRange k v)
    (tiny : ‖w-v‖ ≤ 16/10^18) {l : ℝ} (hl : l ∈ Icc 1 scaleCap) :
    lowerAU k < len (l • w) ∧ len (l • w) < upperAU k := by
  have pos := zero_le_one.trans hl.1
  rw [len_scale pos]
  have hw := p.near tiny
  refine ⟨hw.1.trans_le (le_mul_of_one_le_left (len_nonneg _) hl.1),?_⟩
  have d := triangle v (w-v)
  rw [add_sub_cancel] at d
  have j := len_le_norm (by decide : 3 ≤ 3) (w-v)
  have f := mul_le_mul_of_nonneg_right hl.2 (len_nonneg w)
  unfold scaleCap at f
  linarith only [f,d,j,tiny,p.upper,upper_cap k]

theorem nominal_room {p q : Configuration 3} (v : NominalBands p)
    (close : ‖q - p‖ < 8/10^18) : Room q := by
  intro l hl
  constructor
  · intro i
    exact near_room (v.solar i) (w := q i)
      ((norm_le_pi_norm (q-p) i).trans (by linarith only [close])) hl
  · intro i j ne
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub]
    refine near_room (v.pair i j ne) ?_ hl
    rw [sub_sub_sub_comm]
    exact (pair_norm (q-p) i j).trans (by linarith only [close])

theorem Room.base {q : Configuration 3} (h : Room q) : InBands q := by
  simpa only [one_smul] using h 1 ⟨le_rfl,by norm_num [scaleCap]⟩

open SS9.Wide
variable {v w : SS9.Wide.Node} {r : Tape} {n t : ℕ}

theorem leg_room (h : Section v w n t r) : Leg h.mesh n Room := by
  refine ⟨h.leg.checked,h.leg.clear,?_⟩
  intro i hi s hs q close
  rw [h.width hi] at hs
  exact nominal_room (Piece.nominal_bands (h.valid i hi) hs) close

theorem margin {i : Fin 9} {x : State 3} {E : ℝ}
    (entry : 98/100 ≤ E * standard i ∧ E * standard i ≤ 102/100)
    (near : |alpha i x - E| ≤ 1/5000) :
    972/1000 ≤ alpha i x * standard i ∧ alpha i x * standard i ≤ 1028/1000 := by
  obtain ⟨pos,cap,_⟩ := table i
  have e := mul_le_mul near cap pos.le (by norm_num)
  rw [← abs_of_pos pos,← abs_mul,sub_mul] at e
  obtain ⟨a,b⟩ := abs_le.mp e
  constructor <;> linarith only [a,b,entry.1,entry.2]

open SS9.Coeff SS9L.AxisRead in
theorem margin_tick {i : Fin 9} {p : Point 3} {b : ℚ} {u : ℝ → State 3}
    {l t T : ℝ} (ode : Follows acceleration u 0 T)
    (safe : ∀ s ∈ Icc 0 T, InBands (u s).1)
    (l₀ : 0 ≤ l) (le : l ≤ t) (stop : t ≤ T) (small : t-l ≤ 1/128)
    (entry : Entry p i b) (near : ‖scale (1/32) (u l) - readPoint p‖ < 5/10^18) :
    972/1000 ≤ alpha i (u t) * standard i ∧ alpha i (u t) * standard i ≤ 1028/1000 := by
  have safe₀ := safe l ⟨l₀,le.trans stop⟩
  have c := entry.true_energy safe₀ near
  have ea := (Rat.cast_le (K := ℝ)).mpr entry.band.1
  have eb := (Rat.cast_le (K := ℝ)).mpr entry.band.2
  push_cast at ea eb
  have band : 98/100 ≤ (energy p i b:ℝ)*standard i ∧ (energy p i b:ℝ)*standard i ≤ 102/100 := by
    unfold standard
    constructor <;> linarith only [ea,eb]
  have atZero := transfer (x := u l) band (c.trans (by norm_num))
  have g : root i (u l) ≤ 3 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [(lengths (x := u l) safe₀ i).2.2.1]
    linarith only [atZero.1,(table i).2.2]
  have d := drift i ode safe l₀ le stop
  have e : |root i (u t) - root i (u l)| ≤ 1/30720 := by linarith only [small,d]
  have s : |root i (u t) + root i (u l)| ≤ 6 + 1/30720 := by
    rw [abs_of_nonneg (by unfold root; positivity)]
    linarith only [g,(abs_le.mp e).2]
  have z := mul_le_mul e s (abs_nonneg _) (by norm_num)
  rw [← abs_mul,mul_comm (root i (u t) - root i (u l)),← sq_sub_sq,
    (lengths (x := u t) (safe t ⟨l₀.trans le,stop⟩) i).2.2.1,
      (lengths (x := u l) safe₀ i).2.2.1,sub_sub_sub_cancel_left,abs_sub_comm] at z
  exact margin band (((abs_sub_le _ _ _).trans (add_le_add z c)).trans (by norm_num))

theorem room_axes (h : Section v w n t r) (starts : Starts r n)
    {u : ℝ → State 3} {s a T : ℝ}
    (ode : Follows acceleration u 0 T) (safe : ∀ s ∈ Icc 0 T, InBands (u s).1)
    (shadow : Shadow h.mesh n (rescale (1/32) u) a)
    (h₀ : 0 ≤ a) (l : a ≤ 32*s) (u₁ : 32*s ≤ a + h.mesh.time n) (stop : s ≤ T) :
    AxisRoom (u s) := by
  have inside : 32*s - a ∈ Icc 0 (h.mesh.time n) :=
    ⟨sub_nonneg.mpr l,by linarith only [u₁]⟩
  have q := h.leg.checked
  obtain ⟨i,hi,z,hz,E⟩ := Mesh.locate q.start q.increasing q.positive inside
  have close := shadow i hi
  rw [h.center_at hi.le,rescale] at close
  have width := (q.checks i hi).duration.2
  have L := q.nonneg hi.le
  intro b
  obtain ⟨c,entry⟩ := AxisRead.test_entry (starts i hi) b
  refine margin_tick ode safe ?_ ?_ stop ?_ entry close
  · linarith only [h₀,L]
  · linarith only [E,hz.1]
  · linarith only [E,hz.2,width]

end SS9Wide
end
end
