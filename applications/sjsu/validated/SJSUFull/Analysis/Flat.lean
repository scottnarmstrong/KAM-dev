/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.CanonicalBounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Logic.Equiv.Fin.Basic

/-! Ordering of body blocks in the project's phase type. -/

public section
noncomputable section
namespace SJSUAnalysis.Canonical
open Set Edge Orbital
variable {d : ℕ} {l μ a b t : ℝ} {ν c : Fin 3 → ℝ} {box : Fin 3 → Band}
abbrev Flat (d : ℕ) := Fin (3*d) → ℝ
abbrev Phase (d : ℕ) := Flat d × Flat d

@[expose] def flatten (q : Configuration d) : Flat d :=
  fun k ↦ q (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

@[expose] def blocks (q : Flat d) : Configuration d :=
  fun i j ↦ q (finProdFinEquiv (i,j))

@[expose] def pack (z : State d) : Phase d := (flatten z.1,flatten z.2)
@[expose] def unpack (z : Phase d) : State d := (blocks z.1,blocks z.2)
@[expose] def input (l μ : ℝ) (ν : Fin 3 → ℝ) (z : Phase d) :=
  toPhysical l μ ν (unpack z)

theorem flatten_apply (q : Configuration d) (i : Fin 3) (j : Fin d) :
    flatten q (finProdFinEquiv (i,j)) = q i j := by simp only [flatten,Equiv.symm_apply_apply]

theorem blocks_flatten (q : Configuration d) : blocks (flatten q) = q :=
  funext fun _ ↦ funext fun _ ↦ flatten_apply q _ _

theorem flatten_blocks (q : Flat d) : flatten (blocks q) = q := by
  ext k
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  exact flatten_apply _ _ _

theorem pack_unpack (z : Phase d) : pack (unpack z) = z :=
  Prod.ext (flatten_blocks _) (flatten_blocks _)

theorem unpack_pack (z : State d) : unpack (pack z) = z :=
  Prod.ext (blocks_flatten _) (blocks_flatten _)

theorem flat_derivative {z : ℝ → State d} {f : Phase d}
    (h : BlockEquation μ ν z t) (hf : unpack f =
      (speed μ ν (z t).2,momentumRate μ ν (z t).1)) :
    HasDerivAt (fun s ↦ pack (z s)) f t := by
  have comp {q : ℝ → Configuration d} {b : Flat d}
      (hq : ∀ i, HasDerivAt (fun s ↦ q s i) (blocks b i) t) :
      HasDerivAt (fun s ↦ flatten (q s)) b t := by
    apply hasDerivAt_pi.mpr
    intro k
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    simp only [flatten_apply]
    exact hasDerivAt_pi.mp (hq i) j
  have hu : blocks f.1 = speed μ ν (z t).2 := congrArg Prod.fst hf
  have hv : blocks f.2 = momentumRate μ ν (z t).1 := congrArg Prod.snd hf
  have hq := comp (q := fun s ↦ (z s).1) (b := f.1) (fun i ↦ by rw [hu]; exact (h i).1)
  have hp := comp (q := fun s ↦ (z s).2) (b := f.2) (fun i ↦ by rw [hv]; exact (h i).2)
  exact hq.prodMk hp

end SJSUAnalysis.Canonical
end
