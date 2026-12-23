/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.JoinedFlow
public import SS9.Join150
public import SS9.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pointwise tests across the stored change of coordinates

Both parts use the same coefficient tests. The radius is affine up to
the join and rational in elapsed time from the join onwards.
-/
@[expose] public section
noncomputable section
namespace SS9.Million
open Set Data Coeff Barycentric

def budget : Budget := ⟨220/100,650000000,1/10^38,17/10^18,55/10^24⟩

def directLimits : Limits :=
  ⟨4/10^39,2/10^36,2/10^21,7/10^19,3/10^39,2/10^19,220/100,650000000⟩

def barrier : Barrier := ⟨345/10^22,8/10^21,325/10^10,940000000000⟩

theorem admissible : budget.Admissible := by
  constructor <;> norm_num [budget,Budget.reach,stateUnit]

theorem valid : directLimits.Valid budget := by
  constructor <;> norm_num [directLimits,budget]

theorem cost :
    budget.C * (1/10^32 + stateUnit) + (32*150000) * budget.rate ≤ budget.R := by
  norm_num [budget,Budget.rate,Budget.forcing,Budget.reach,Budget.joinError,stateUnit,matrixUnit]

theorem jump : 467 * budget.R ≤ barrier.a - barrier.d := by
  norm_num [budget,barrier]

theorem fits : barrier.Fits (32*850000) (3/10^19) := by
  constructor <;> norm_num [barrier,Barrier.radius]

theorem governs : barrier.Governs budget budget.ε budget.D (3/10^19) := by
  constructor
  · rintro r ⟨hr,top⟩
    constructor <;> norm_num [Budget.resize,budget,Budget.reach,stateUnit] <;> linarith
  · rintro r ⟨hr,_⟩
    norm_num [Budget.resize,budget,Budget.meanRate,Budget.reach,Budget.joinError,barrier,
      stateUnit,matrixUnit]
    linarith only [hr,sq_nonneg r]

abbrev PathMesh := Mesh (Configuration 3)

structure Leg (m : PathMesh) (N : ℕ) (W : Configuration 3 → Prop) : Prop where
  checked : m.Checked (newton kappa masses) (newtonJac kappa masses) budget N
  clear : ∀ i < N, ∀ t ∈ Icc 0 (m.width i), Distances ((m.arc i).state t).1
  bands : ∀ i < N, ∀ t ∈ Icc 0 (m.width i), ∀ q,
    ‖q - ((m.arc i).state t).1‖ < 8/10^18 → W q

def Stable (W : Configuration 3 → Prop) (x₀ : State 3) (T : ℝ) : Prop :=
  ∃ x : ℝ → Phase 9 3, x 0 = embed masses x₀ ∧
    Follows (absolute (32^2*kappa) masses) x 0 T ∧
    (∀ y, y 0 = embed masses x₀ → Follows (absolute (32^2*kappa) masses) y 0 T →
      EqOn x y (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, barycenter masses (x t).1 = 0 ∧ barycenter masses (x t).2 = 0 ∧
      Separated (relative (x t).1) ∧ W (relative (x t).1)

variable {m n : PathMesh} {M N : ℕ} {W : Configuration 3 → Prop}
    {x₀ : State 3} {T : ℝ}

theorem Leg.within (leg : Leg m M W) {x : ℝ → State 3} {δ : ℝ}
    (inside : ∀ i < M, ∀ t ∈ Icc 0 (m.width i),
      ‖(x (m.time i + t)).1 - ((m.arc i).state t).1‖ ≤ δ)
    (lt : δ < 8/10^18) : ∀ t ∈ Icc 0 (m.time M), W (x t).1 := by
  intro t ht
  obtain ⟨i,hi,s,hs,rfl⟩ := Mesh.locate leg.checked.start leg.checked.increasing
    leg.checked.positive ht
  exact leg.bands i hi s hs _ ((inside i hi s hs).trans_lt lt)

theorem physical {x : ℝ → State 3} {u : ℝ}
    (finish : u = 32*T) (ini : x 0 = scale (1/32) x₀)
    (ode : Follows (newton kappa masses) x 0 u)
    (uniq : ∀ y, y 0 = scale (1/32) x₀ → Follows (newton kappa masses) y 0 u →
      EqOn x y (Icc 0 u)) (safe : ∀ s ∈ Icc 0 u, Separated (x s).1)
    (range : ∀ s ∈ Icc 0 u, W (x s).1) : Stable W x₀ T := by
  obtain ⟨y,hy,dy,uy,rest⟩ := joined_inertial finish ini ode uniq safe
  refine ⟨y,hy,dy,uy,fun s hs ↦ ⟨(rest s hs).1,(rest s hs).2.1,(rest s hs).2.2,?_⟩⟩
  have rel : Follows acceleration (fun t ↦ observe (y t)) 0 T :=
    map_orbit (relativeMap 3) (relative_law _ _) dy
  have d := rel.rescale (r := 1/32) (U := 32*T) (by norm_num) (by ring)
  change Follows (newton ((1/32)^2 * (32^2*kappa)) masses) _ _ _ at d
  rw [show (1/32)^2 * (32^2 * kappa) = kappa by ring, ← finish] at d
  have eq := uniq _ (by simp only [rescale,mul_zero,hy,observe_embed]) d
  have time : 32*s ∈ Icc 0 u :=
    ⟨mul_nonneg (by norm_num) hs.1,
      by rw [finish];exact mul_le_mul_of_nonneg_left hs.2 (by norm_num)⟩
  have goal := range _ time
  rw [eq time, rescale, show 1/32*(32*s) = s by ring] at goal
  exact goal

theorem Leg.starting (leg : Leg m M W) (start : (m.node 0).center = stored)
    (endtime : m.time M ≤ 32*150000) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    ∃ x, x 0 = scale (1/32) x₀ ∧ Follows (newton kappa masses) x 0 (m.time M) ∧
      (∀ y, y 0 = scale (1/32) x₀ → Follows (newton kappa masses) y 0 (m.time M) →
        EqOn x y (Icc 0 (m.time M))) ∧
      (∀ s ∈ Icc 0 (m.time M), Separated (x s).1) ∧
      (∀ s ∈ Icc 0 (m.time M), W (x s).1) ∧
      ‖(m.node M).coeff (x (m.time M))‖ ≤ budget.R := by
  have pos := Budget.rate_nonneg admissible
  let a := budget.C * (1/10^32 + stateUnit)
  have pay : a + m.time M * budget.rate ≤ budget.R :=
    (add_le_add_right (mul_le_mul_of_nonneg_right endtime pos) a).trans cost
  have v : m.Varying (newton kappa masses) (newtonJac kappa masses)
      (fun _ ↦ budget) (fun i ↦ m.node (i+1))
      (fun i ↦ a + m.time i * budget.rate) (fun _ ↦ 1) (fun _ ↦ budget.rate) M := by
    refine ⟨leg.checked.positive,leg.checked.start,leg.checked.checks,fun _ _ ↦ admissible,
      fun _ _ ↦ Vertex.Change.same _,fun _ _ ↦ pos,fun _ _ ↦ Or.inl le_rfl,?_,?_⟩
    · intro i hi
      have q := mul_le_mul_of_nonneg_right (leg.checked.mono hi le_rfl) pos
      dsimp only [Mesh.width]
      linarith only [q,pay]
    · intro i _
      dsimp only [Mesh.width]
      exact le_of_eq (by ring)
  have close : ‖epoch - (m.node 0).center‖ ≤ stateUnit := start.symm ▸ rounding
  have box' : ‖scale (1/32) x₀ - epoch‖ ≤ 1/10^32 := by
    have r := (scale_shrinks x₀ initial).trans box
    rw [show scale (1/32) initial = epoch by simp [scale,initial,smul_smul]] at r
    exact r
  obtain ⟨x,hx,dx,ux,ax,r,tube⟩ :=
    continued_orbit parameters v leg.clear
      (by rw [leg.checked.start,zero_mul,add_zero]) close box'
  exact ⟨x,hx,dx,ux,ax,leg.within (δ := budget.reach) tube
    (by norm_num [budget,Budget.reach,stateUnit]),(r M le_rfl).trans pay⟩

theorem Leg.early (leg : Leg m M W) (start : (m.node 0).center = stored)
    (finish : m.time M = 32*T) (early : T ≤ 150000) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Stable W x₀ T := by
  obtain ⟨x,hx,dx,ux,ax,cx,_⟩ := leg.starting start
    (finish.trans_le (mul_le_mul_of_nonneg_left early (by norm_num))) box
  exact physical finish hx dx ux ax cx

theorem Leg.later (leg : Leg m M W) (more : Leg n N W)
    (start : (m.node 0).center = stored) (date : m.time M = 32*150000)
    (att : Join.Attached Join.Later.data (m.node 0) (m.node M) (n.node 0))
    (endtime : n.time N = 32*(T-150000)) (cap : T ≤ 1000000)
    (box : ‖x₀ - initial‖ ≤ 1/10^32) : Stable W x₀ T := by
  obtain ⟨x,hx,dx,ux,ax,cx,last⟩ := leg.starting start date.le box
  have back (u : State 3) : ‖(n.node 0).frame.symm u‖ ≤ 2000000000 * ‖u‖ :=
    ((more.checked.checks 0 more.checked.positive).left.backward _).trans
      (mul_le_mul_of_nonneg_right (by norm_num [budget]) (norm_nonneg _))
  have entry : ‖(n.node 0).coeff (x (m.time M))‖ ≤ barrier.a - barrier.d := by
    have ch := att.change_bound Join.Later.data_verified.norms back
      ((m.node M).coeff (x (m.time M)))
    rw [Vertex.reconstruct,att.center] at ch
    exact ch.trans ((mul_le_mul_of_nonneg_left last (by norm_num)).trans jump)
  obtain ⟨y,hy,dy,uy,ay,_,tube⟩ := Barrier.continued parameters more.checked
    (Or.inl ⟨rfl,rfl⟩) (by linarith only [endtime,cap] : n.time N ≤ 32*850000)
    fits governs more.clear entry
  have cy := more.within tube (by norm_num [Budget.resize,budget,Budget.reach,stateUnit])
  obtain ⟨z,hz,dz,uz,l,r⟩ := joined (leg.checked.nonneg (le_refl M))
    (more.checked.nonneg (le_refl N)) hx dx ux hy dy uy
  refine physical (by linarith only [date,endtime] : m.time M + n.time N = 32*T) hz dz uz ?_ ?_
  · intro t ht
    rcases le_total t (m.time M) with left | right
    · rw [l ⟨ht.1,left⟩]
      exact ax _ ⟨ht.1,left⟩
    · rw [r ⟨right,ht.2⟩]
      exact ay _ ⟨sub_nonneg.mpr right,sub_le_iff_le_add'.mpr ht.2⟩
  · intro t ht
    rcases le_total t (m.time M) with left | right
    · rw [l ⟨ht.1,left⟩]
      exact cx _ ⟨ht.1,left⟩
    · rw [r ⟨right,ht.2⟩]
      exact cy _ ⟨sub_nonneg.mpr right,sub_le_iff_le_add'.mpr ht.2⟩

end SS9.Million
end
end
