/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.SizeResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A local trajectory through the change of frame

The time origin can be any earlier checkpoint. The two polynomial
paths meet at year 150,000 in the archive. The actual statement begins
at the leftmost supplied state, with no hypothesis about earlier dates.
-/
@[expose] public section
noncomputable section
namespace SS9L.Restart
open SS9 SS9.Million SS9.Data SS9.Bands SS9.Coeff SS9.Wide SS9L.Size Set

variable {m n : PathMesh} {M N : ℕ} {x₀ : State 3} {T : ℝ}

/-- The two frames and the common centre suffice for this transfer. -/
structure Change (d : Join.Transfer) (a b : Join.Node) : Prop where
  last : ∀ x, a.frame x = Join.act d.last x
  next : ∀ x, b.frame x = Join.act d.next x
  center : a.center = b.center

theorem Change.bound {a b : Join.Node} {d : Join.Transfer} (h : Change d a b) (norms : Join.Norms d)
    (back : ∀ x, ‖b.frame.symm x‖ ≤ 2000000000 * ‖x‖) (z : State 3) :
    ‖b.coeff z‖ ≤ 467 * ‖a.coeff z‖ := by
  let c := a.coeff z
  let w := Join.act d.change c
  have residual : ‖a.frame c - b.frame w‖ ≤ 1/10^20 * ‖c‖ := by
    rw [norm_sub_rev,h.next,h.last]
    dsimp only [w]
    exact Join.action_error (A := d.next) (B := d.change) (C := d.last) norms.first c
  have eq : b.frame.symm (a.frame c - b.frame w) = b.coeff z - w := by
    rw [map_sub,b.frame.symm_apply_apply]
    dsimp only [c]
    rw [Vertex.reconstruct,h.center]
    rfl
  have err := back (a.frame c-b.frame w)
  rw [eq] at err
  have H := Join.action_bound (by norm_num) norms.change c
  norm_num at H
  refine (norm_le_norm_sub_add _ w).trans ?_
  change ‖b.coeff z - w‖ + ‖Join.act d.change c‖ ≤ 467 * ‖c‖
  linarith only [H,err,residual,norm_nonneg c]

theorem first (leg : Leg m M InBands) (cap : m.time M ≤ 32*150000)
    (box : ‖scale (1/32) x₀ - (m.node 0).center‖ ≤ 1/10^32) :
    ∃ x, x 0 = scale (1/32) x₀ ∧ Follows (newton kappa masses) x 0 (m.time M) ∧
      (∀ y, y 0 = scale (1/32) x₀ → Follows (newton kappa masses) y 0 (m.time M) →
        EqOn x y (Icc 0 (m.time M))) ∧
      (∀ t ∈ Icc 0 (m.time M), Separated (x t).1) ∧
      (∀ t ∈ Icc 0 (m.time M), InBands (x t).1) ∧
      ‖(m.node M).coeff (x (m.time M))‖ ≤ budget.R := by
  have pos := Budget.rate_nonneg admissible
  let a := budget.C * (1/10^32 + stateUnit)
  have pay : a + m.time M * budget.rate ≤ budget.R :=
    (add_le_add_right (mul_le_mul_of_nonneg_right cap pos) a).trans cost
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
  obtain ⟨x,hx,dx,ux,ax,r,tube⟩ :=
    continued_orbit parameters v leg.clear
      (by rw [leg.checked.start,zero_mul,add_zero])
      (by norm_num [stateUnit]) box
  exact ⟨x,hx,dx,ux,ax,leg.within (δ := budget.reach) tube
    (by norm_num [budget,Budget.reach,stateUnit]),(r M le_rfl).trans pay⟩

theorem motion (leg : Leg m M InBands) (more : Leg n N InBands)
    (left : m.time M ≤ 32*150000) (right : n.time N ≤ 32*850000)
    (link : Change Join.Later.data (m.node M) (n.node 0)) (finish : m.time M + n.time N = 32*T)
    (box : ‖scale (1/32) x₀ - (m.node 0).center‖ ≤ 1/10^32) : Motion x₀ T := by
  obtain ⟨x,hx,dx,ux,ax,cx,last⟩ := first leg left box
  have back (u : State 3) : ‖(n.node 0).frame.symm u‖ ≤ 2000000000 * ‖u‖ :=
    ((more.checked.bounded (Nat.zero_le _)).backward _).trans
      (mul_le_mul_of_nonneg_right (by norm_num [budget]) (norm_nonneg _))
  have entry := (link.bound Join.Later.data_verified.norms back (x (m.time M))).trans
    ((mul_le_mul_of_nonneg_left last (by norm_num)).trans jump)
  obtain ⟨y,hy,dy,uy,ay,_,tube⟩ := Barrier.continued parameters more.checked
    (Or.inl ⟨rfl,rfl⟩) right fits governs more.clear entry
  have cy := more.within tube (by norm_num [Budget.resize,budget,Budget.reach,stateUnit])
  obtain ⟨z,hz,dz,uz,l,r⟩ := joined (leg.checked.nonneg (le_refl M))
    (more.checked.nonneg (le_refl N)) hx dx ux hy dy uy
  refine physical finish hz dz uz ?_ ?_
  · intro t ht
    rcases le_total t (m.time M) with e | e
    · rw [l ⟨ht.1,e⟩]
      exact ax _ ⟨ht.1,e⟩
    · rw [r ⟨e,ht.2⟩]
      exact ay _ ⟨sub_nonneg.mpr e,sub_le_iff_le_add'.mpr ht.2⟩
  · intro t ht
    rcases le_total t (m.time M) with e | e
    · rw [l ⟨ht.1,e⟩]
      exact cx _ ⟨ht.1,e⟩
    · rw [r ⟨e,ht.2⟩]
      exact cy _ ⟨sub_nonneg.mpr e,sub_le_iff_le_add'.mpr ht.2⟩

theorem track (leg : Leg m M InBands) (more : Leg n N InBands)
    (left : m.time M ≤ 32*150000) (right : n.time N ≤ 32*850000)
    (link : Change Join.Later.data (m.node M) (n.node 0))
    (box : ‖scale (1/32) x₀ - (m.node 0).center‖ ≤ 1/10^32)
    {x : ℝ → State 3} (ini : x 0 = scale (1/32) x₀)
    (dx : Follows (newton kappa masses) x 0 (m.time M + n.time N)) :
    Shadow m M x 0 ∧ Shadow n N x (m.time M) := by
  have split := dx.last (leg.checked.nonneg (le_refl M))
  have prefixOde := dx.restrict (le_add_of_nonneg_right (more.checked.nonneg (le_refl N)))
  refine ⟨short leg left (by norm_num [stateUnit]) box ini prefixOde,?_⟩
  obtain ⟨y,_,_,uy,_,_,last⟩ := first leg left box
  have back (u : State 3) : ‖(n.node 0).frame.symm u‖ ≤ 2000000000 * ‖u‖ :=
    ((more.checked.bounded (Nat.zero_le _)).backward _).trans
      (mul_le_mul_of_nonneg_right (by norm_num [budget]) (norm_nonneg _))
  have entry : ‖(n.node 0).coeff (x (m.time M))‖ ≤ barrier.a - barrier.d := by
    rw [← uy x ini prefixOde (show m.time M ∈ Icc 0 (m.time M) from
      ⟨leg.checked.nonneg (le_refl M),le_rfl⟩)]
    exact (link.bound Join.Later.data_verified.norms back _).trans
      ((mul_le_mul_of_nonneg_left last (by norm_num)).trans jump)
  obtain ⟨w,_,_,uw,_,nodes,_⟩ := Barrier.continued parameters more.checked
    (Or.inl ⟨rfl,rfl⟩) right fits governs more.clear entry
  intro i hi
  have time : n.time i ∈ Icc 0 (n.time N) :=
    ⟨more.checked.nonneg hi.le,more.checked.mono hi.le le_rfl⟩
  have agree : w (n.time i) = x (m.time M+n.time i) := uw _ split.1 split.2 time
  have e := (nodes i hi.le).trans (fits.range ⟨time.1,time.2.trans right⟩).2
  have f := (more.checked.bounded hi.le).forward ((n.node i).coeff (w (n.time i)))
  rw [Vertex.reconstruct] at f
  rw [← agree]
  exact f.trans_lt ((mul_le_mul_of_nonneg_left e admissible.b).trans_lt (by norm_num [budget]))

variable {u v w z : Node} {i j : Nat}

theorem detailed (h : Part i 19200000 M u v) (g : Part 19200000 j N w z)
    (last : v.frame = Join.Later.last) (next : w.frame = Join.Later.later)
    (same : v.state = w.state) (cap : j ≤ 128000000)
    (x₀ : State 3) (box : ‖x₀ - localInitial u‖ ≤ 1/10^32) :
    Detailed x₀ ((↑(j-i):ℝ)/128) := by
  obtain ⟨r,q,a⟩ := (h.path Bulk.correct).tape
  obtain ⟨s,b,c⟩ := (g.path Bulk.correct).tape
  have link : Change Join.Later.data (q.mesh.node M) (b.mesh.node 0) := by
    constructor
    · intro x
      rw [q.frame_at (le_refl _),q.last,last]
      rfl
    · intro x
      rw [b.frame_at (Nat.zero_le _),b.first,next]
      rfl
    · rw [q.center_at (le_refl _),q.last,b.center_at (Nat.zero_le _),b.first]
      apply congrArg readPoint
      funext y
      change (v.state (Join.address y) : ℚ) / fine = (w.state (Join.address y) : ℚ) / fine
      rw [same]
  have entry : ‖scale (1/32) x₀ - (q.mesh.node 0).center‖ ≤ 1/10^32 := by
    rw [q.center_at (Nat.zero_le _),q.first]
    have H := (scale_shrinks x₀ _).trans box
    rw [show scale (1/32) (localInitial u) = readPoint u.point by
      simp [localInitial,scale,smul_smul]] at H
    exact H
  have ltime : q.mesh.time M ≤ 32*150000 := by
    rw [q.end_time,Nat.cast_mul,Nat.cast_sub h.dates.le,Nat.cast_ofNat,Nat.cast_ofNat]
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  have rtime : b.mesh.time N ≤ 32*850000 := by
    rw [b.end_time,Nat.cast_mul,Nat.cast_sub g.dates.le,Nat.cast_ofNat,Nat.cast_ofNat]
    have H : (j:ℝ) ≤ 128000000 := by exact_mod_cast cap
    linarith only [H]
  have finish : q.mesh.time M + b.mesh.time N = 32 * ((↑(j-i):ℝ)/128) := by
    rw [q.end_time,b.end_time,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub g.dates.le,
      Nat.cast_sub h.dates.le,Nat.cast_sub (h.dates.le.trans g.dates.le)]
    push_cast
    ring
  refine strengthen (motion q.leg b.leg ltime rtime link finish entry) ?_
  intro x ode safe ini d t ht
  rw [← finish] at d
  obtain ⟨l,r'⟩ := track q.leg b.leg ltime rtime link entry ini d
  rcases le_total (32*t) (q.mesh.time M) with e | e
  · exact axes q a ode safe l le_rfl (by linarith only [ht.1]) (by simpa only [zero_add]) ht.2
  · exact axes b c ode safe r' (q.leg.checked.nonneg le_rfl) e
      (by linarith only [finish,ht.2]) ht.2

end SS9L.Restart
end
end
