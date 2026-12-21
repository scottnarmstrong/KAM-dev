/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Stages.Plans
import Mathlib.Tactic.NormNum

/-!
Ten billion years each way in 10 stages. Each comparison includes
one large join per 10,000 steps. The inequalities concern scalar
radii only. They are independent of any proposed trajectory.
-/

public section
noncomputable section
namespace SJSUQuadratic.Stages.TenBillion
open SJSUReplay.Giga (Plan)
open Long.Design

@[expose] def spec := design 10000000000 (1/10^24)

theorem stage1 : (part spec 400000 (1052/10^16) (1317/10^16)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem stage2 : (part spec 400000 (1317/10^16) (1653/10^16)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem stage3 : (part spec 400000 (1653/10^16) (2081/10^16)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem stage4 : (part spec 400000 (2081/10^16) (2632/10^16)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem stage5 : (part spec 400000 (2632/10^16) (3351/10^16)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem stage6 : (part spec 400000 (3351/10^16) (4306/10^16)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem stage7 : (part spec 400000 (4306/10^16) (5612/10^16)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem stage8 : (part spec 400000 (5612/10^16) (7490/10^16)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem stage9 : (part spec 400000 (7490/10^16) (10492/10^16)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem stage10 : (part spec 400000 (10492/10^16) (19100/10^16)).Fits := by
  constructor
  · constructor <;> norm_num [part,spec,design,limits,Tensor.tight]
  all_goals norm_num [part,spec,design,limits,Tensor.tight,Plan.ticks,total,restart,ordinary,
    price,rate,Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

theorem cover : Covers spec 40000000000 (1052/10^16) (19100/10^16) := by
  have pos : 0 < (400000 : ℕ) := by decide
  have h1 := single pos stage1
  have h2 := h1.append (single pos stage2) (by decide)
  have h3 := h2.append (single pos stage3) (by decide)
  have h4 := h3.append (single pos stage4) (by decide)
  have h5 := h4.append (single pos stage5) (by decide)
  have h6 := h5.append (single pos stage6) (by decide)
  have h7 := h6.append (single pos stage7) (by decide)
  have h8 := h7.append (single pos stage8) (by decide)
  have h9 := h8.append (single pos stage9) (by decide)
  have h10 := h9.append (single pos stage10) (by decide)
  exact h10

end SJSUQuadratic.Stages.TenBillion
end
