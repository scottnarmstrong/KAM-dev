/-
Copyright (c) 2026. All rights reserved.
-/
module
public import YearSeries

/-!
# A block of annual proofs together with its observations

The chronological data are shared by the proof of the trajectory and
the proof about the zeros. Adjacent blocks must have exactly the same
state on the boundary and the same twelve reported components there.
-/
@[expose] public section
noncomputable section
namespace SS9L.Census
open SS9
open SS9.Wide (Node)
open Recorded (Table stack)

structure Block (r : Table) (k m c : ℕ) (a b : Node) : Prop where
  series : Verified r k m c
  path : History r k m a b

variable {r s : Table} {k m n i c h : ℕ} {a b d : Node}

theorem History.last (x : History r k m a b)
    (q : fits (r m) b = true)
    (one : Size.Part (128*(k+m)) (128*(k+m+1)) i b d)
    (u : fits (r (m+1)) d = true) :
    History r k (m+1) a d := by
  have more : History (tail r m) (k+m) 1 b d := History.one one q u
  have all := History.join x more rfl
  rw [put_back] at all
  exact all

theorem Block.join (x : Block r k m c a b) (y : Block s (k+m) n h b d)
    (same : r m = s 0) : Block (stack r s m) k (m+n) (c+h) a d :=
  ⟨x.series.join y.series same, x.path.join y.path same⟩

theorem Block.early (x : Block r 0 m c a b) (cap : m ≤ 150000)
    (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Outcome x₀ m c :=
  x.path.early x.series cap x₀ box

end SS9L.Census
end
end
