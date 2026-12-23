/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Turn.Acceleration
public import Turn.Walk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The projected angular momentum and section tests at mesh vertices
-/
@[expose] public section
noncomputable section
namespace K47N.Turn
open K47 K47.Packed K47.Coeff K47.Edge

structure Point4 where
  x : ℝ
  y : ℝ
  u : ℝ
  v : ℝ

def det (p : Point4) : ℝ := p.x*p.v - p.y*p.u

def tol (i : Fin 4) : ℝ := (velTol i.val : ℝ)/1000
def gate (i : Fin 4) : ℝ := (gateTol i.val : ℝ)/1000

def sample (v : Node) (i : Fin 4) : Point4 :=
  ⟨(coord v i 0 : ℝ)/unitDen, (coord v i 1 : ℝ)/unitDen,
    (coord v i 12 : ℝ)/unitDen, (coord v i 13 : ℝ)/unitDen⟩

structure Valid (i : Fin 4) (p : Point4) : Prop where
  height : 1/10^10 < |p.y|
  sx : |p.u| < 0.41
  sy : |p.v| < 0.41
  zones : 0.15 < p.y ∨ p.y < -0.15 ∨ p.x < -0.15 ∨ 0.15 < p.x ∧ gate i < p.v
  angular : tol i * (|p.x| + |p.y|) + 0.085 < det p

theorem denom_pos : 0 < (unitDen : ℝ) := by norm_num [unitDen,both,massB,fine]

theorem conversion (x y u v : ℤ) (i : Fin 4)
    (hy : signTest y = true)
    (hu : 100*(u.natAbs : ℤ) < 41*unitDen)
    (hv : 100*(v.natAbs : ℤ) < 41*unitDen)
    (wide' : wide x y v i.val = true) (rot : turning x y u v i.val = true) :
    Valid i ⟨(x:ℝ)/unitDen,(y:ℝ)/unitDen,(u:ℝ)/unitDen,(v:ℝ)/unitDen⟩ := by
  have pos := denom_pos
  simp only [signTest,decide_eq_true_eq,Int.natCast_natAbs] at hy hu hv
  simp only [wide,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at wide'
  simp only [turning,decide_eq_true_eq,Int.natCast_natAbs] at rot
  have a : (unitDen : ℝ) < 10^10 * |(y : ℝ)| := by exact_mod_cast hy
  have b : 100*|(u:ℝ)| < 41*(unitDen:ℝ) := by exact_mod_cast hu
  have c : 100*|(v:ℝ)| < 41*(unitDen:ℝ) := by exact_mod_cast hv
  have h : ((velTol i.val:ℝ) * (|(x:ℝ)| + |(y:ℝ)|) + 85*(unitDen:ℝ))*unitDen <
      1000*((x:ℝ)*v-y*u) := by exact_mod_cast rot
  constructor
  · rw [abs_div,abs_of_pos pos,lt_div_iff₀ pos]
    linarith only [a]
  · rw [abs_div,abs_of_pos pos,div_lt_iff₀ pos]
    linarith only [b]
  · rw [abs_div,abs_of_pos pos,div_lt_iff₀ pos]
    linarith only [c]
  · simp only [lt_div_iff₀ pos,div_lt_iff₀ pos]
    rcases wide' with ((s|s)|s)|⟨s,t⟩
    · have : 150*(unitDen:ℝ) < 1000*y := by exact_mod_cast s
      exact .inl (by linarith only [this])
    · have : 1000*(y:ℝ) < -150*unitDen := by exact_mod_cast s
      exact .inr (.inl (by linarith only [this]))
    · have : 1000*(x:ℝ) < -150*unitDen := by exact_mod_cast s
      exact .inr (.inr (.inl (by linarith only [this])))
    · have hx : 150*(unitDen:ℝ) < 1000*x := by exact_mod_cast s
      have ht : (gateTol i.val:ℝ)*unitDen < 1000*v := by exact_mod_cast t
      exact .inr (.inr (.inr ⟨by linarith only [hx],by unfold gate;linarith only [ht]⟩))
  · simp only [tol,abs_div,abs_of_pos pos,det]
    field_simp
    linarith only [h]

theorem valid {v : Node} {i : Fin 4} (h : safe v i.val = true) : Valid i (sample v i) := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hy,hu⟩,hv⟩,wide'⟩,rot⟩ := h
  exact conversion _ _ _ _ _ hy hu hv wide' rot

def mark (p q : Point4) : ℕ := if 0 < p.x ∧ p.y < 0 ∧ 0 < q.y then 1 else 0

theorem mark_sample (v w : Node) (i : Fin 4) :
    mark (sample v i) (sample w i) = hit v w i.val := by
  simp only [mark,sample,hit,lt_div_iff₀ denom_pos,div_lt_iff₀ denom_pos,
    zero_mul,Int.cast_pos,Int.cast_lt_zero]

def xy (i : Fin 4) (x : State 3) : Point4 :=
  ⟨project i x.1 0, project i x.1 1, project i x.2 0, project i x.2 1⟩

theorem at_point (v : Node) (i : Fin 4) : xy i (readPoint v.point) = sample v i := by
  have h : ∀ a : ℕ, (coord v i a:ℝ)/unitDen =
      (v.state (a+3*i.val):ℝ)/fine - weight i * ((v.state a:ℝ)/fine) := by
    intro a
    by_cases e : i = 0
    · subst i
      norm_num [coord,unitDen,both,massB,weight,fine]
      ring
    · have ne : i.val ≠ 0 := fun p ↦ e (Fin.ext p)
      norm_num [coord,unitDen,both,massB,weight,e,ne,fractionB,Data.masses,fine]
      ring
  simp only [xy,readPoint,project,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Node.point,
    Join.address_apply,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,sample,h]
  norm_num [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  rw [show 1 + (3*i.val + 12) = 3*i.val + 13 by omega]

end K47N.Turn
end
end
