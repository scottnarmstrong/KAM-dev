/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.SizeNodes
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# From a left endpoint test to three-percent bounds on a real interval

The reciprocal semimajor axis is compared at the left endpoint. The
square root used for the derivative estimate changes by at most 1/30720
before the next endpoint.
-/
@[expose] public section
noncomputable section
namespace SS9L.AxisRead
open SS9 SS9.Wide SS9.Coeff SS9.ExtendedAxis SS9.Bands

theorem read_eq (v : Node) (i : Fin 9) (f : Fin 2) (a : Fin 3) :
    component v i f a = v.point (f,i,a) := by
  simp only [component,Node.point,Join.address_apply]
  rw [show 27*f.val+(3*i.val+a.val) = a.val+3*i.val+27*f.val by omega]

theorem square_eq (v : Node) (i : Fin 9) (f : Fin 2) :
    square v i f = sumSq v.point f i := by
  simp only [sumSq,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  unfold square
  rw [← read_eq,← read_eq,← read_eq]
  rfl

theorem mass_eq (i : Fin 9) : mass i = parameter i := by
  unfold parameter mass
  rw [← weights_eq]
  norm_num [solarMass,solarNum,solarDen]

theorem test_entry {v : Node} (h : test v = true) (i : Fin 9) :
    ∃ b, Entry v.point i b := by
  have H := every_at h i.val i.isLt
  simp only [size,Bool.and_eq_true,decide_eq_true_eq] at H
  obtain ⟨clock,pos,cap,lo,hi,ea,eb⟩ := H
  have q : square v i 0 = sumSq v.point 0 i := square_eq v i (0:Fin 2)
  have w : square v i 1 = sumSq v.point 1 i := square_eq v i (1:Fin 2)
  refine ⟨reciprocal (square v i 0),?_,pos,cap,?_,?_⟩
  · intro j
    rw [← read_eq]
    exact abs_le.mpr (of_decide_eq_true (every_at clock j.val j.isLt))
  · rw [← q]
    exact abs_le.mpr ⟨lo,hi⟩
  · rw [energy,← w,← mass_eq]
    exact ⟨ea,eb⟩

end SS9L.AxisRead

namespace SS9.ExtendedAxis
open Set Bands Coeff SS9L.AxisRead

def standard (i : Fin 9) : ℝ := (reference i.val:ℝ) / 1000

def Within (x : State 3) : Prop :=
  ∀ i, 0 < alpha i x ∧ 97/100*standard i ≤ semimajor i x ∧ semimajor i x ≤ 103/100*standard i

theorem table (i : Fin 9) : 0 < standard i ∧ standard i ≤ 40 ∧ upper i ≤ 8 := by
  fin_cases i <;> norm_num [standard,reference,upper,lowerAU,low]

theorem transfer {i : Fin 9} {x : State 3} {E : ℝ}
    (entry : 98/100 ≤ E * standard i ∧ E * standard i ≤ 102/100)
    (near : |alpha i x - E| ≤ 1/5000) :
    0 < alpha i x ∧ 97/100*standard i ≤ semimajor i x ∧ semimajor i x ≤ 103/100*standard i := by
  obtain ⟨pos,cap,_⟩ := table i
  have e := mul_le_mul near cap pos.le (by norm_num)
  rw [← abs_of_pos pos,← abs_mul,sub_mul] at e
  obtain ⟨a,b⟩ := abs_le.mp e
  have P : 0 < alpha i x :=
    pos_of_mul_pos_left (by linarith only [a,entry.1] : 0 < alpha i x * standard i) pos.le
  rw [semimajor,le_div_iff₀ P,div_le_iff₀ P]
  exact ⟨P,by linarith only [b,entry.2],by linarith only [a,entry.1]⟩

theorem over_tick {i : Fin 9} {p : Point 3} {b : ℚ} {u : ℝ → State 3}
    {l t T : ℝ} (ode : Follows acceleration u 0 T)
    (safe : ∀ s ∈ Icc 0 T, InBands (u s).1)
    (l₀ : 0 ≤ l) (le : l ≤ t) (stop : t ≤ T) (small : t-l ≤ 1/128)
    (entry : Entry p i b) (near : ‖scale (1/32) (u l) - readPoint p‖ < 5/10^18) :
    0 < alpha i (u t) ∧ 97/100*standard i ≤ semimajor i (u t) ∧
      semimajor i (u t) ≤ 103/100*standard i := by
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
  exact transfer band (((abs_sub_le _ _ _).trans (add_le_add z c)).trans (by norm_num))

end SS9.ExtendedAxis
end
end
