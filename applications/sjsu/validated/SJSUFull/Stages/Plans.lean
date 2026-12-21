/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Stages.Orbit

/-!
The proposed inverse norm is bounded by 9.99 times the duration in
years, as in the tighter design. The absolute row sums of the frame
and quadratic tensor may now reach 3 and 1, respectively.
-/

public section
noncomputable section
namespace SJSUQuadratic.Stages
open Long Long.Design Tensor

@[expose] def limits (T : ℕ) : Limits :=
  { tight T with frame := 3*2^96, bend := 2^96 }

/-- The two radius fields are replaced on each part. -/
@[expose] def design (T : ℕ) (ρ : ℝ) : Design :=
  ⟨(limits T).plan,3,10*T,1,1/10^10,1/10^11,0,0,ρ⟩

theorem compatible (T : ℕ) (ρ : ℝ) : Compatible (limits T) (design T ρ) := by
  constructor <;> norm_num [limits,design]

end SJSUQuadratic.Stages
end
