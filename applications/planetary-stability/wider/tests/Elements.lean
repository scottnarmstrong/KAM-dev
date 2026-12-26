/-
Copyright (c) 2026. All rights reserved.
-/
module
import SS9Wide.Benchmark

/-! Inspect the independent analytic reduction, including all its hypotheses. -/
public section
open SS9 SS9Wide.Elements

example (x : State 3) (box : Benchmark x) (control : Control x 1000000) :
    SS9L.Size.Detailed x 1000000 :=
  million_if_controlled x box control

#print axioms SS9Wide.Elements.Guard.bands
#print axioms SS9Wide.Elements.Guard.within
#print axioms SS9Wide.Elements.energy_derivative
#print axioms SS9Wide.Elements.eccentricity_derivative
#print axioms SS9Wide.Elements.Benchmark.safe
#print axioms SS9Wide.Elements.million_if_controlled
end
