/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.SizeTape
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# State errors at observation times before and after the frame change
-/
@[expose] public section
noncomputable section
namespace SS9L.Size
open SS9 SS9.Data SS9.Million Set

variable {m n : PathMesh} {M N : ℕ} {W : Configuration 3 → Prop}
    {x : ℝ → State 3} {x₀ z : State 3}

theorem close_epoch {x₀ : State 3} (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    ‖scale (1/32) x₀ - epoch‖ ≤ 1/10^32 := by
  have r := (scale_shrinks x₀ initial).trans box
  rw [show scale (1/32) initial = epoch by simp [scale,initial,smul_smul]] at r
  exact r

theorem short (leg : Leg m M W) (endtime : m.time M ≤ 32*150000)
    (center : ‖z - (m.node 0).center‖ ≤ stateUnit) (box : ‖x₀ - z‖ ≤ 1/10^32)
    (ini : x 0 = x₀) (dx : Follows (newton kappa masses) x 0 (m.time M)) :
    Shadow m M x 0 := by
  have pay : budget.C * (1/10^32 + stateUnit) + m.time M * budget.rate ≤ budget.R :=
    (add_le_add_right (mul_le_mul_of_nonneg_right endtime
      (Budget.rate_nonneg admissible)) _).trans cost
  obtain ⟨y,_,_,uy,_,nodes,_⟩ :=
    confined_orbit parameters leg.checked leg.clear admissible pay center box
  intro i hi
  have time : m.time i ∈ Icc 0 (m.time M) :=
    ⟨leg.checked.nonneg hi.le,leg.checked.mono hi.le le_rfl⟩
  rw [zero_add,← uy x ini dx time]
  exact (nodes i hi.le).trans_lt (by norm_num [budget])

theorem early (leg : Leg m M W) (start : (m.node 0).center = stored)
    (endtime : m.time M ≤ 32*150000) (box : ‖x₀ - initial‖ ≤ 1/10^32)
    (ini : x 0 = scale (1/32) x₀) (dx : Follows (newton kappa masses) x 0 (m.time M)) :
    Shadow m M x 0 :=
  short leg endtime (start.symm ▸ rounding) (close_epoch box) ini dx

theorem late (leg : Leg m M W) (more : Leg n N W)
    (first : (m.node 0).center = stored) (date : m.time M = 32*150000)
    (link : Join.Attached Join.Later.data (m.node 0) (m.node M) (n.node 0))
    (endtime : n.time N ≤ 32*850000) (box : ‖x₀ - initial‖ ≤ 1/10^32)
    (ini : x 0 = scale (1/32) x₀)
    (dx : Follows (newton kappa masses) x 0 (m.time M + n.time N)) :
    Shadow m M x 0 ∧ Shadow n N x (m.time M) := by
  have split := dx.last (leg.checked.nonneg (le_refl M))
  have prefixOde := dx.restrict (le_add_of_nonneg_right (more.checked.nonneg (le_refl N)))
  refine ⟨early leg first date.le box ini prefixOde,?_⟩
  obtain ⟨y,_,_,uy,_,_,last⟩ := leg.starting first date.le box
  have back (u : State 3) : ‖(n.node 0).frame.symm u‖ ≤ 2000000000 * ‖u‖ :=
    ((more.checked.bounded (Nat.zero_le _)).backward _).trans
      (mul_le_mul_of_nonneg_right (by norm_num [budget]) (norm_nonneg _))
  have entry : ‖(n.node 0).coeff (x (m.time M))‖ ≤ barrier.a - barrier.d := by
    have ch := link.change_bound Join.Later.data_verified.norms back
      ((m.node M).coeff (y (m.time M)))
    rw [Vertex.reconstruct,link.center] at ch
    rw [← uy x ini prefixOde (show m.time M ∈ Icc 0 (m.time M) from
      ⟨leg.checked.nonneg (le_refl M),le_rfl⟩)]
    exact ch.trans ((mul_le_mul_of_nonneg_left last (by norm_num)).trans jump)
  obtain ⟨w,_,_,uw,_,nodes,_⟩ := Barrier.continued parameters more.checked
    (Or.inl ⟨rfl,rfl⟩) endtime fits governs more.clear entry
  intro i hi
  have time : n.time i ∈ Icc 0 (n.time N) :=
    ⟨more.checked.nonneg hi.le,more.checked.mono hi.le le_rfl⟩
  have agree : w (n.time i) = x (m.time M+n.time i) := uw _ split.1 split.2 time
  have e := (nodes i hi.le).trans (fits.range ⟨time.1,time.2.trans endtime⟩).2
  have f := (more.checked.bounded hi.le).forward ((n.node i).coeff (w (n.time i)))
  rw [Vertex.reconstruct] at f
  rw [← agree]
  exact f.trans_lt ((mul_le_mul_of_nonneg_left e admissible.b).trans_lt (by norm_num [budget]))

end SS9L.Size
end
end
