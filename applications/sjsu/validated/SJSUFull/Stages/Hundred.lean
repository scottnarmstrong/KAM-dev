/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Stages.Plans
import Mathlib.Tactic.NormNum

/-!
A hundred million years each way in 8 stages. Each comparison includes
one large join per 10,000 steps. The inequalities concern scalar
radii only. They are independent of any proposed trajectory.
-/

public section
noncomputable section
namespace SJSUQuadratic.Stages.Hundred
open SJSUReplay.Giga (Plan)
open Long.Design

@[expose] def spec := design 100000000 (1/10^19)

theorem stage1 : (part spec 5000 (11361/10^14) (11859/10^14)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem stage2 : (part spec 5000 (11859/10^14) (12436/10^14)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem stage3 : (part spec 5000 (12436/10^14) (13118/10^14)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem stage4 : (part spec 5000 (13118/10^14) (13947/10^14)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem stage5 : (part spec 5000 (13947/10^14) (14995/10^14)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem stage6 : (part spec 5000 (14995/10^14) (16408/10^14)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem stage7 : (part spec 5000 (16408/10^14) (18558/10^14)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem stage8 : (part spec 5000 (18558/10^14) (24500/10^14)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem cover : Covers spec 400000000 (11361/10^14) (24500/10^14) := by
  have pos : 0 < (5000 : ℕ) := by decide
  have h1 := single pos stage1
  have h2 := h1.append (single pos stage2) (by decide)
  have h3 := h2.append (single pos stage3) (by decide)
  have h4 := h3.append (single pos stage4) (by decide)
  have h5 := h4.append (single pos stage5) (by decide)
  have h6 := h5.append (single pos stage6) (by decide)
  have h7 := h6.append (single pos stage7) (by decide)
  have h8 := h7.append (single pos stage8) (by decide)
  exact h8

end SJSUQuadratic.Stages.Hundred
end
