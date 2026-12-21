/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Stages.Append
public import SJSUFull.LongQuadratic.Result

/-!
Use a scalar schedule to control one common orbit, frame and second
variation. Changing the scalar comparison leaves the checked samples
and the polynomial data unchanged.
-/

public section
noncomputable section
namespace SJSUQuadratic.Stages
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUReplay Long Long.Design

@[expose] def data (b : Extension) (a : Series) (d : Design) (r R : ℕ → ℝ) : Data Plane :=
  { b.data a d with r := r, R := R }

variable {b : Extension} {a : Series} {d : Design} {rev : Bool}
variable {n m k : ℕ} {s t x : ℝ} {r R : ℕ → ℝ}

theorem reindex (h : b.Checked a d rev n) :
    b.Checked a (part d k s x) rev n :=
  ⟨⟨h.ready.start,h.ready.good,h.ready.path⟩,h.frame,h.bound,h.initial,
    h.final,h.derivative,h.defect⟩

theorem steps (h : b.Checked a d rev n) (g : (part d k s x).Fits)
    (w : Schedule d m s t r R) (hn : n ≤ m) :
    (data b a d r R).Steps (newton (l^2) c) n ε D d.L Giga.U Giga.V d.W := by
  have hh : b.Checked a (part d k s x) rev n := reindex h
  have reg := planarRegime masses.gravity masses.exact
  refine ⟨fun _ ↦ hh.control g,?_,fun _ ↦ hh.meeting g,
    fun i hi ↦ w.step i (hi.trans_le hn)⟩
  intro i hi
  exact (hh.polynomial hi).good reg (by norm_num [ε]) (by norm_num [ε]) (by norm_num [D])
    g.defect (hh.control g hi.le) (hh.meeting g hi)

theorem entry {x₀ z : Phase} (h : b.Checked a d rev n) (g : (part d k s x).Fits)
    (w : Schedule d m s t r R)
    (hs : ‖z-SJSUPacked.readPoint (SJSUReplay.initial rev) 160‖ ≤ 1/2^160)
    (hx : ‖x₀-z‖ ≤ d.ρ) : (b.chart a 0).Inside x₀ (r 0) := by
  have hh : b.Checked a (part d k s x) rev n := reindex h
  have first := hh.entry (x₀ := x₀) (z := z) g hs hx
  rw [atZero] at first
  rw [w.start]
  exact first

end SJSUQuadratic.Stages
end
