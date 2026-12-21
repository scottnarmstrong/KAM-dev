/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Evidence
import Mathlib.Tactic.NormNum

/-!
Physical enclosures from the executable tests. The length of a prefix
counts quarter years, separately in each direction. The supplied proofs
must start at zero and end at exactly the claimed index.
-/

public section
noncomputable section
namespace SJSUQuadratic.Tensor
open Long Long.Design
variable {n : ℕ}

theorem tenOK : Compatible (tight 10000000) tenMillion := by
  constructor <;> norm_num [tight,tenMillion,recipe]

theorem hundredOK : Compatible (tight 100000000) hundredMillion := by
  constructor <;> norm_num [tight,hundredMillion,recipe]

theorem billionOK : Compatible (tight 1000000000) oneBillion := by
  constructor <;> norm_num [tight,oneBillion,recipe]

theorem broadOK : Compatible wide broad := by
  constructor <;> norm_num [wide,broad]

theorem ten (h : Both (tight 10000000) n) (hp : 0 < n) (hn : n ≤ 40000000) :
    SJSUFeed.Region n (1/10^17) := by
  have t := region tenMillion_fits (h.evidence tenOK) hp hn
  norm_num [tenMillion,recipe] at t ⊢
  exact t

theorem hundred (h : Both (tight 100000000) n) (hp : 0 < n) (hn : n ≤ 400000000) :
    SJSUFeed.Region n (1/10^19) := by
  have t := region hundredMillion_fits (h.evidence hundredOK) hp hn
  norm_num [hundredMillion,recipe] at t ⊢
  exact t

theorem billion (h : Both (tight 1000000000) n) (hp : 0 < n) (hn : n ≤ 4000000000) :
    SJSUFeed.Region n (1/10^21) := by
  have t := region oneBillion_fits (h.evidence billionOK) hp hn
  norm_num [oneBillion,recipe] at t ⊢
  exact t

theorem widerLimits (h : Both wide n) (hp : 0 < n) (hn : n ≤ 4000000000) :
    SJSUFeed.Region n (2/10^22) := by
  have t := region broad_fits (h.evidence broadOK) hp hn
  norm_num [broad] at t ⊢
  exact t

end SJSUQuadratic.Tensor
end
