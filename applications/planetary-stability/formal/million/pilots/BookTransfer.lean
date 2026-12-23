/-
Copyright (c) 2026. All rights reserved.
-/
module
public import BookMotion
public import SS9.JoinedPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Consecutive records on either side of a frame change

Each book keeps the original step numbers and dates. The local mesh
subtracts the first date. At year 150,000 the two descriptions use
different frames for the same position and velocity. The local
polynomial tests in this file are hypotheses.
-/
@[expose] public section
noncomputable section
namespace SS9.Log.Window
open SS9.Coeff SS9.Edge Set SS9.Million

structure Input (z : Stream) (r : Block) : Prop where
  cuts : z.cuts (r.offset+r.steps) = z.cuts r.offset + r.halves
  vertices : ∀ i, r.offset ≤ i → i ≤ r.offset+r.steps →
    VertexRows r (z.basis i) (z.proposal i)
  joins : ∀ i, r.offset ≤ i → i < r.offset+r.steps → z.Joins i
  fields : ∀ i, r.offset ≤ i → i < r.offset+r.steps →
    ResidualTest (z.piece i) (z.width i) solarMass planetRatios directLimits
  solar : ∀ i, r.offset ≤ i → i < r.offset+r.steps → ∀ j : Fin 9,
    SquareTest r.band j.val (z.width i) ((z.piece i).q j)
  pair : ∀ i, r.offset ≤ i → i < r.offset+r.steps → ∀ j l : Fin 9, j ≠ l →
    SquareTest r.band (pairIndex j l) (z.width i) ((z.piece i).q j-(z.piece i).q l)

structure Ready (p : Band) (d : Ranges) : Prop where
  matrices : p.matrices 3 650000000 = true
  forward : 100*(p.forward+1) ≤ 220*2^48
  lengths : d.check p = true

variable {p : Band} {d : Ranges} {s : Book} {z : Stream} {r : Block}
  {a b k n u v : ℕ}

theorem Ready.frame (room : Ready p d) (order : r.Ordered p)
    {f g : Square 3} (test : VertexRows r f g) (x : Point 3) :
    FrameTest (continuedCorner x f g) directLimits.B directLimits.inv := by
  have H := Band.frames room.matrices order test x
  norm_num only [Nat.cast_ofNat] at H
  refine ⟨H.small,H.positive,?_,H.inverse,H.defect⟩
  intro i
  have cap := (Nat.cast_le (α := ℚ)).mpr
    ((Nat.mul_le_mul_left 100 (Nat.add_le_add_right order.limits.forward 1)).trans room.forward)
  push_cast at cap
  change magnitude f i ≤ (220:ℚ)/100
  linarith only [cap,test.forward i]

structure Section (d : Ranges) (z : Stream) (a b k n : ℕ) : Prop where
  pos : 0 < n
  endtime : z.time (k+n) - z.time k = 32*((b:ℚ)-a)
  nodes : ∀ i ≤ n, FrameTest (z.continued.node (k+i)) directLimits.B directLimits.inv
  steps : ∀ i < n, ArcTest (z.piece (k+i)) (z.width (k+i)) solarMass planetRatios directLimits
    (z.continued.node (k+i)) (z.continued.node (k+(i+1)))
  bands : ∀ i < n, ∀ t ∈ Icc 0 (z.width (k+i):ℝ), ∀ q,
    ‖q - read (z.piece (k+i)).q t‖ < 8/10^18 → d.During q

theorem section_of_ledger
    (book : Ledger p s (128*a) k u (128*b) (k+n) v)
    (room : Ready p d) (pos : 0 < n) (tests : ∀ r, s.contains r → Input z r) :
    Section d z a b k n := by
  refine ⟨pos,?_,?_,?_,?_⟩
  · have eq : 2*(k+n) + 2*(128*a) + z.cuts k = 2*(128*b) + z.cuts (k+n) + 2*k := by
      refine book.chain (P := fun t i ↦
        2*i + 2*(128*a) + z.cuts k = 2*t + z.cuts i + 2*k) (by omega) ?_
      intro r hr good prior
      rw [(tests r hr).cuts,good.length]
      have := good.duration
      omega
    have eq' := congrArg (fun t : ℕ ↦ (t:ℚ)) eq
    push_cast at eq'
    unfold Stream.time
    push_cast
    linarith only [eq']
  · intro i hi
    obtain ⟨r,hr,l,h⟩ := book.locate (k+(i-1)) (by omega) (by omega)
    exact room.frame (book.ordered hr)
      ((tests r hr).vertices (k+i) (by omega) (by omega)) (z.center (k+i))
  · intro i hi
    obtain ⟨r,hr,l,h⟩ := book.locate (k+i) (by omega) (by omega)
    have j := (tests r hr).joins (k+i) l h
    exact ⟨z.width_bounds _,(tests r hr).fields _ l h,j.state,j.columns⟩
  · intro i hi t ht q close
    obtain ⟨r,hr,l,u⟩ := book.locate (k+i) (by omega) (by omega)
    have limit := (book.ordered hr).limits
    constructor
    · intro j
      have H := Ranges.inner room.lengths limit (k := j.val) (by omega)
        ((tests r hr).solar _ l u j) ht
      exact H.near ((norm_le_pi_norm (q-read (z.piece (k+i)).q t) j).trans
        (by linarith only [close]))
    · intro j m ne
      have H := Ranges.inner room.lengths limit (pair_index j m ne).2
        ((tests r hr).pair _ l u j m ne) ht
      rw [signed_line] at H
      apply H.near
      rw [sub_sub_sub_comm]
      exact (pair_norm (q-read (z.piece (k+i)).q t) j m).trans (by linarith only [close])

private theorem vertex_apply {a : Corner 3} {b c : ℚ} (h : FrameTest a b c) (w : State 3) :
    h.vertex.frame w = readMap a.F w := by rfl

namespace Section
variable {a b k n : ℕ} (h : Section d z a b k n)
include h

def mesh : PathMesh where
  time i := ((z.time (k+i) - z.time k:ℚ):ℝ)
  node i := if hi : i ≤ n then (h.nodes i hi).vertex else (h.nodes 0 (Nat.zero_le _)).vertex
  arc i := stepPath (z.piece (k+i)).q (z.piece (k+i)).y

theorem node_at {i : ℕ} (hi : i ≤ n) : h.mesh.node i = (h.nodes i hi).vertex := by
  simp only [mesh,dite_eq_left hi]

theorem width (i : ℕ) : h.mesh.width i = (z.width (k+i):ℝ) := by
  simp only [Mesh.width,mesh,← Rat.cast_sub,sub_sub_sub_cancel_right]
  rw [← z.duration]
  rfl

theorem finish : h.mesh.time n = 32*((b:ℝ)-a) := by
  change ((z.time (k+n)-z.time k:ℚ):ℝ) = _
  rw [h.endtime,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_natCast,Rat.cast_natCast]

theorem at_frame (i : ℕ) (hi : i ≤ n) (x : State 3) :
    (h.mesh.node i).frame x = readMap (z.basis (k+i)) x := by
  rw [h.node_at hi,vertex_apply]
  rfl

theorem at_state (i : ℕ) (hi : i ≤ n) :
    (h.mesh.node i).center = readPoint (z.center (k+i)) := by
  rw [h.node_at hi]
  rfl

theorem checked : h.mesh.Checked (newton Data.kappa Data.masses)
    (newtonJac Data.kappa Data.masses) budget n := by
  refine ⟨h.pos,?_,?_⟩
  · simp only [mesh,Nat.add_zero,sub_self,Rat.cast_zero]
  · intro i hi
    have mass : MassBound (ratios planetRatios) := ratios_eq.symm ▸ Data.parameters.mass
    have pass := (h.steps _ hi).checked (h.nodes _ hi.le) (h.nodes _ hi) admissible Million.valid
      solar_pos mass
    rw [solar_eq,ratios_eq] at pass
    rw [h.width,h.node_at hi.le,h.node_at hi]
    exact pass

theorem leg : Leg h.mesh n d.During := by
  refine ⟨h.checked,?_,?_⟩
  · intro i hi t ht
    rw [h.width] at ht
    exact (h.steps i hi).field.distances ht
  · intro i hi t ht
    rw [h.width] at ht
    exact h.bands i hi t ht

end Section

/-- The state is compared before any rounding to a physical unit. -/
structure Interface (z w : Stream) (m : ℕ) : Prop where
  start : z.basis 0 = Join.square Join.Later.first
  last : z.basis m = Join.square Join.Later.last
  next : w.basis m = Join.square Join.Later.later
  center : z.center m = w.center m

variable {w : Stream} {m y : ℕ}

theorem transfer (left : Section d z 0 150000 0 m)
    (right : Section d w 150000 y m n) (att : Interface z w m) :
    Join.Attached Join.Later.data (left.mesh.node 0) (left.mesh.node m) (right.mesh.node 0) := by
  constructor
  · intro x
    rw [left.at_frame _ (Nat.zero_le _)]
    simp only [Nat.zero_add,att.start]
    rfl
  · intro x
    rw [left.at_frame _ (le_refl _)]
    simp only [Nat.zero_add,att.last]
    rfl
  · intro x
    rw [right.at_frame _ (Nat.zero_le _)]
    simp only [Nat.add_zero,att.next]
    rfl
  · rw [left.at_state _ (le_refl _),right.at_state _ (Nat.zero_le _)]
    simp only [Nat.zero_add,Nat.add_zero,att.center]

theorem motion (left : Section d z 0 150000 0 m)
    (right : Section d w 150000 y m n) (att : Interface z w m)
    (cap : y ≤ 1000000) (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    d.Motion x₀ y := by
  have start : (left.mesh.node 0).center = Data.stored := by
    rw [left.at_state _ (Nat.zero_le _)]
    exact grid_eq
  exact left.leg.later right.leg start (by simpa using left.finish) (transfer left right att)
    (by simpa using right.finish) (by exact_mod_cast cap) box

end SS9.Log.Window
end
end
