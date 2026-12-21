/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Rectangle

/-! Initial rectangles with a rational center and component widths. -/

public section
noncomputable section
namespace SJSUQuadratic.Finite
open SJSURational SJSURational.Planar

@[expose] def cube (p : Point 2) (ρ : ℚ) : Rectangle :=
  ⟨p,fun _ ↦ ρ⟩

@[expose] def weight (i : Index) : ℚ := if i.1 = 0 then 1 else 139

@[expose] def expanded (δ : ℚ) : Rectangle :=
  ⟨epoch,fun i ↦ weight i*δ + (1/10^23 + 1/2^160)⟩

end SJSUQuadratic.Finite
end
