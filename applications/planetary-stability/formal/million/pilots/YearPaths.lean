/-
Copyright (c) 2026. All rights reserved.
-/
module
public import YearNodes
public import SS9L.SizeResult
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Attaching annual data to a sequence of checked intervals

A history provides a path to the endpoint and a path to each
anniversary. Uniqueness forces the solution used in every prefix
estimate to be the same one. Only the two positions and two
velocities are compared with the numerical table.
-/
@[expose] public section
noncomputable section
namespace SS9L.Census
open SS9 SS9.Bands SS9.Edge SS9.Data SS9.Million SS9.ExtendedAxis SS9.Coeff
open SS9.Wide (Node)
open SS9L.Size Set
open Recorded (Table stack)

structure History (r : Table) (k m : ℕ) (a b : Node) : Prop where
  start : fits (r 0) a = true
  full : ∃ n, Part (128*k) (128*(k+m)) n a b
  samples : ∀ i, 0 < i → i ≤ m →
    ∃ n u, Part (128*k) (128*(k+i)) n a u ∧ fits (r i) u = true

variable {r s : Table} {i j k m n : ℕ} {a b d e : Node}

theorem History.one (h : Part (128*k) (128*(k+1)) n a b)
    (l : fits (r 0) a = true) (u : fits (r 1) b = true) :
    History r k 1 a b := by
  refine ⟨l,⟨_,h⟩,?_⟩
  intro i p q
  rw [show i=1 by omega]
  exact ⟨_,b,h,u⟩

theorem History.join (l : History r k m a b) (u : History s (k+m) n b d)
    (eq : r m = s 0) : History (stack r s m) k (m+n) a d := by
  obtain ⟨_,p⟩ := l.full
  obtain ⟨_,q⟩ := u.full
  refine ⟨by rw [left_at eq (Nat.zero_le _)]; exact l.start,
    ⟨_,by rw [← Nat.add_assoc]; exact p.join q⟩,?_⟩
  intro i h t
  by_cases small : i ≤ m
  · rw [left_at eq small]
    exact l.samples i h small
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge small)
  obtain ⟨_,w,f,ok⟩ := u.samples z (by omega) (by omega)
  rw [right_at,← Nat.add_assoc]
  exact ⟨_,w,p.join f,ok⟩

variable {T : ℝ} {x₀ : State 3} {u : ℝ → State 3}

theorem scaled_prefix (ode : Follows acceleration u 0 T) {R : ℝ} (h : R ≤ T)
    {Y : ℝ} (time : Y = 32 * R) :
    Follows (newton kappa masses) (rescale (1/32) u) 0 Y := by
  have H := (ode.restrict h).rescale (r := 1/32) (U := Y)
    (by norm_num) (by rw [time]; ring)
  change Follows (newton ((1/32)^2 * (32^2*kappa)) masses) _ _ _ at H
  rw [show (1/32)^2 * (32^2 * kappa) = kappa by ring] at H
  exact H

theorem at_start (h : Part 0 j n a b) (box : ‖x₀ - initial‖ ≤ 1/10^32)
    (init : u 0 = x₀) :
    ‖scale (1/32) (u 0) - readPoint a.point‖ ≤ 5/10^18 := by
  obtain ⟨_,q,_⟩ := (h.path Bulk.correct).tape
  have c := q.start_center (h.anchored rfl)
  rw [q.center_at (Nat.zero_le _),q.first] at c
  rw [init,c]
  have z := norm_sub_le_norm_sub_add_norm_sub (scale (1/32) x₀) epoch stored
  exact z.trans ((add_le_add (Size.close_epoch box) rounding).trans (by norm_num [stateUnit]))

theorem early_end (h : Part 0 (128*j) n a b) (cap : j ≤ 150000)
    (box : ‖x₀ - initial‖ ≤ 1/10^32) (init : u 0 = x₀)
    (ode : Follows acceleration u 0 T) (stop : (j:ℝ) ≤ T) :
    ‖scale (1/32) (u j) - readPoint b.point‖ ≤ 5/10^18 := by
  obtain ⟨_,q,_⟩ := (h.path Bulk.correct).tape
  have finish : q.mesh.time n = 32 * j := by
    rw [q.end_time,Nat.sub_zero,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have limit : q.mesh.time n ≤ 32*150000 := by
    rw [finish]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap) (by norm_num)
  obtain ⟨x,_,_,unique,_,_,endBound⟩ :=
    q.leg.starting (q.start_center (h.anchored rfl)) limit box
  have eq := unique _ (by simp only [rescale,mul_zero,init]) (scaled_prefix ode stop finish)
    (show q.mesh.time n ∈ Icc 0 (q.mesh.time n) from ⟨q.leg.checked.nonneg le_rfl,le_rfl⟩)
  have f := (q.leg.checked.bounded (le_refl n)).forward ((q.mesh.node n).coeff (x (q.mesh.time n)))
  have near := f.trans (mul_le_mul_of_nonneg_left endBound admissible.b)
  rw [Vertex.reconstruct,eq,rescale,finish,show 1/32*(32*↑j) = (j:ℝ) by ring,
      q.center_at le_rfl,q.last] at near
  exact near.trans (by norm_num [budget])

theorem late_end (p : Part 0 19200000 m a b) (h : Part 19200000 (128*j) n d e)
    (link : Interface a b d) (cap : j ≤ 1000000)
    (box : ‖x₀ - initial‖ ≤ 1/10^32) (init : u 0 = x₀)
    (ode : Follows acceleration u 0 T) (stop : (j:ℝ) ≤ T) :
    ‖scale (1/32) (u j) - readPoint e.point‖ ≤ 5/10^18 := by
  obtain ⟨_,q,_⟩ := (p.path Bulk.correct).tape
  obtain ⟨_,z,_⟩ := (h.path Bulk.correct).tape
  have date : q.mesh.time m = 32*150000 := by norm_num [q.end_time]
  have finish : q.mesh.time m + z.mesh.time n = 32*j := by
    rw [date,z.end_time,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h.dates.le,
      Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have limit : z.mesh.time n ≤ 32*850000 := by
    have H : (j:ℝ) ≤ 1000000 := by exact_mod_cast cap
    linarith only [date,finish,H]
  let x := rescale (1/32) u
  have dx := scaled_prefix ode stop finish
  have split := dx.last (q.leg.checked.nonneg (le_refl m))
  have prefixOde := dx.restrict (le_add_of_nonneg_right (z.leg.checked.nonneg (le_refl n)))
  obtain ⟨y,_,_,uy,_,_,last⟩ :=
    q.leg.starting (q.start_center (p.anchored rfl)) date.le box
  have back (v : State 3) : ‖(z.mesh.node 0).frame.symm v‖ ≤ 2000000000 * ‖v‖ :=
    ((z.leg.checked.bounded (Nat.zero_le _)).backward _).trans
      (mul_le_mul_of_nonneg_right (by norm_num [budget]) (norm_nonneg _))
  have entry : ‖(z.mesh.node 0).coeff (x (q.mesh.time m))‖ ≤ barrier.a - barrier.d := by
    have att := link.attach q z
    have ch := att.change_bound Join.Later.data_verified.norms back
      ((q.mesh.node m).coeff (y (q.mesh.time m)))
    rw [Vertex.reconstruct,att.center] at ch
    rw [← uy x (by simp only [x,rescale,mul_zero,init]) prefixOde
      (show q.mesh.time m ∈ Icc 0 (q.mesh.time m) from
        ⟨q.leg.checked.nonneg (le_refl m),le_rfl⟩)]
    exact ch.trans ((mul_le_mul_of_nonneg_left last (by norm_num)).trans jump)
  obtain ⟨w,_,_,uw,_,nodes,_⟩ := Barrier.continued parameters z.leg.checked
    (Or.inl ⟨rfl,rfl⟩) limit SS9.Million.fits governs z.leg.clear entry
  have time : z.mesh.time n ∈ Icc 0 (z.mesh.time n) :=
    ⟨z.leg.checked.nonneg le_rfl,le_rfl⟩
  have eq : w (z.mesh.time n) = x (q.mesh.time m+z.mesh.time n) := uw _ split.1 split.2 time
  have bound := (nodes n le_rfl).trans (SS9.Million.fits.range ⟨time.1,limit⟩).2
  have f := (z.leg.checked.bounded (le_refl n)).forward ((z.mesh.node n).coeff (w (z.mesh.time n)))
  have near := f.trans (mul_le_mul_of_nonneg_left bound admissible.b)
  dsimp only [x] at eq
  rw [Vertex.reconstruct,eq,rescale,finish,show 1/32*(32*↑j) = (j:ℝ) by ring,
      z.center_at le_rfl,z.last] at near
  exact near.trans (by norm_num [budget])
end SS9L.Census
end
end
