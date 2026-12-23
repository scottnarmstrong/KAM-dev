/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.Connect
public import SS9L.Route
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# From a finite piece of the numerical tape to a checked flow

The second part starts from a checkpoint, so its frame tests must be
available without making any assumption about the epoch.
-/
@[expose] public section
noncomputable section
namespace SS9L
open SS9 SS9.Wide SS9.Coeff SS9.Bands SS9.Million Set

variable {v w : Node} {r : Tape} {n t : ℕ}

namespace Section
variable (h : Section v w n t r)
include h

theorem frames (i : ℕ) (hi : i ≤ n) :
    FrameTest (r.node i).corner directLimits.B directLimits.inv := by
  cases i with
  | zero => exact (h.valid 0 h.positive).left_ok
  | succ i => exact (h.valid i hi).right_ok

def mesh : PathMesh where
  time i := ((r.stamp i:ℚ)/8:ℚ)
  node i := if a : i ≤ n then (h.frames i a).vertex else (h.frames 0 (Nat.zero_le _)).vertex
  arc i := stepPath (r.piece i).segment.q (r.piece i).segment.y

theorem node_at {i : ℕ} (hi : i ≤ n) : h.mesh.node i = (h.frames i hi).vertex := by
  simp only [mesh, dite_eq_left hi]

theorem center_at {i : ℕ} (hi : i ≤ n) : (h.mesh.node i).center = readPoint (r.node i).point := by
  rw [h.node_at hi]
  rfl

omit h in
theorem apply_vertex {a : Corner 3} {b c : ℚ} (f : FrameTest a b c) (x : State 3) :
    f.vertex.frame x = readMap a.F x := by rfl

theorem frame_at {i : ℕ} (hi : i ≤ n) (x : State 3) :
    (h.mesh.node i).frame x = Join.act (r.node i).frame x := by
  rw [h.node_at hi,apply_vertex]
  change readMap (Join.square (r.node i).frame) x = _
  rfl

theorem width {i : ℕ} (hi : i < n) :
    h.mesh.width i = ((r.piece i).width:ℝ) := by
  have eq : (r.stamp (i+1):ℚ)/8 - (r.stamp i:ℚ)/8 = (r.piece i).width := by
    rw [h.clock i hi,Piece.width,Piece.inv,ticks]
    split <;> push_cast <;> ring
  exact (Rat.cast_sub _ _).symm.trans (congrArg (fun q : ℚ ↦ (q:ℝ)) eq)

theorem start_center (a : anchor v = true) : (h.mesh.node 0).center = Data.stored := by
  rw [h.center_at (Nat.zero_le _),h.first]
  have key : v.point = initialPoint := by
    rw [← First.epoch_point]
    funext j
    exact congrArg (fun z : ℤ ↦ (z:ℚ)/fine)
      (beq_iff_eq.mp (every_at a _ (Join.address j).isLt))
  rw [key,grid_eq]

theorem end_time : h.mesh.time n = (t:ℝ)/8 := by
  change (((r.stamp n:ℚ)/8:ℚ):ℝ) = _
  rw [h.stop]
  push_cast
  rfl

theorem leg : Leg h.mesh n InBands := by
  constructor
  · refine ⟨h.positive,?_,?_⟩
    · change (((r.stamp 0:ℚ)/8:ℚ):ℝ) = _
      simp [h.start]
    · intro i hi
      have mass : MassBound (ratios planetRatios) := ratios_eq.symm ▸ Data.parameters.mass
      have a := (h.valid i hi).arc.checked (h.frames i hi.le) (h.frames (i+1) hi)
        admissible Million.valid solar_pos mass
      rw [solar_eq,ratios_eq] at a
      rw [h.width hi,h.node_at hi.le,h.node_at hi]
      exact a
  · intro i hi s hs
    rw [h.width hi] at hs
    exact (h.valid i hi).residual.distances hs
  · intro i hi s hs q close
    rw [h.width hi] at hs
    exact (Piece.nominal_bands (h.valid i hi) hs).near close
end Section

/-- Only the coordinates compared in the join estimate are pinned.
The inverse proposals at opposite ends need not agree across a rebase. -/
structure Interface (u v w : Node) : Prop where
  start : u.frame = Join.Later.first
  last : v.frame = Join.Later.last
  next : w.frame = Join.Later.later
  same : v.state = w.state

variable {u a : Node} {b : Tape} {m d j : ℕ}

theorem Interface.attach (h : Interface u v w) (i : Section u v n t r) (k : Section w a m d b) :
    Join.Attached Join.Later.data (i.mesh.node 0) (i.mesh.node n) (k.mesh.node 0) := by
  constructor
  · intro x
    rw [i.frame_at (Nat.zero_le _),i.first,h.start]
    rfl
  · intro x
    rw [i.frame_at (le_refl _),i.last,h.last]
    rfl
  · intro x
    rw [k.frame_at (Nat.zero_le _),k.first,h.next]
    rfl
  · rw [i.center_at (le_refl _),i.last,k.center_at (Nat.zero_le _),k.first]
    apply congrArg readPoint
    funext j
    change (v.state (Join.address j) : ℚ) / fine = (w.state (Join.address j) : ℚ) / fine
    rw [h.same]

abbrev Motion (x₀ : State 3) (T : ℝ) : Prop := Stable InBands x₀ T

variable {test : Evaluation}

theorem Slice.early (h : Slice test 0 j n u v) (ok : NextCorrect test)
    (cap : j ≤ 19200000) (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Motion x₀ (j/128) := by
  obtain ⟨q,hq⟩ := (h.path ok).section_exists
  refine hq.leg.early (hq.start_center (h.anchored rfl)) ?_ ?_ box
  · rw [hq.end_time,Nat.sub_zero,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 128)]
    norm_num
    exact_mod_cast cap

theorem Slice.later (h : Slice test 0 19200000 n u v)
    (g : Slice test 19200000 j m w a) (ok : NextCorrect test) (matchFrames : Interface u v w)
    (cap : j ≤ 128000000) (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Motion x₀ (j/128) := by
  obtain ⟨q,hq⟩ := (h.path ok).section_exists
  obtain ⟨s,hs⟩ := (g.path ok).section_exists
  refine hq.leg.later hs.leg (hq.start_center (h.anchored rfl)) ?_
    (matchFrames.attach hq hs) ?_ ?_ box
  · rw [hq.end_time]
    norm_num
  · rw [hs.end_time,Nat.cast_mul,Nat.cast_sub g.dates.le,Nat.cast_ofNat,Nat.cast_ofNat]
    ring
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 128)]
    norm_num
    exact_mod_cast cap

end SS9L
end
end
