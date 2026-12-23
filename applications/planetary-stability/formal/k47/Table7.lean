/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47.Result
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Kepler-47 at BJD 2454965.000

Decimal input as printed in Orosz et al. (2019), Table 7, p. 53.
Columns are A, B, b, d, c. Units are solar masses, AU and days.
-/
@[expose] public section
noncomputable section
namespace K47.Table7

def m : Fin 5 → ℝ := ![9.573912601143495e-01,3.416626576742950e-01,
  6.208164703811071e-06,5.711706000000001e-05,9.530601983442541e-06]

def x : Fin 5 → ℝ := ![2.092317942847221e-02,-5.866162141774457e-02,
  1.302102743834203e-01,2.398289447308760e-01,-3.872087634688049e-01]

def y : Fin 5 → ℝ := ![-1.364205200783173e-05,3.791628623967441e-05,
  8.812713793817102e-04,8.391663271667140e-04,5.540095504781927e-03]

def z : Fin 5 → ℝ := ![-1.988193746560007e-03,5.649120240556342e-03,
  2.500211844794519e-01,-6.478290001132635e-01,9.270974333301998e-01]

def vx : Fin 5 → ℝ := ![1.350420386068420e-03,-3.786681230811973e-03,
  -3.299902928667536e-02,2.207346827176963e-02,-1.773342551338714e-02]

def vy : Fin 5 → ℝ := ![1.239137665559171e-04,-3.471736278879929e-04,
  1.256761297656883e-04,-3.936013341278077e-04,4.205823582940745e-04]

def vz : Fin 5 → ℝ := ![1.835286133723581e-02,-5.142910738078619e-02,
  1.739447523236208e-02,8.701783937203954e-03,-7.191666020340975e-03]

def k : ℝ := 0.01720209895

/-- Subtract A, then rotate the published axes to (x,z,-y). -/
def convert (u v w : Fin 5 → ℝ) (i : Fin 4) : Edge.Vec 3 :=
  ![u i.succ - u 0, w i.succ - w 0, v 0 - v i.succ]

/-- Positions use a quarter AU. Velocities use a quarter AU per Julian year. -/
def state : State 3 := ((4 : ℝ) • convert x y z, (4 * (365.25 : ℝ)) • convert vx vy vz)

def central : ℝ := 4^3 * 365.25^2 * k^2 * m 0

def ratios (i : Fin 4) : ℝ := m i.succ / m 0

theorem gravity : central = 256^2 * Data.kappa := by
  norm_num [central,k,m,Data.kappa]

theorem mass_ratios : ratios = Data.masses := by
  funext i
  fin_cases i <;> norm_num [ratios,m,Data.masses]

theorem at_epoch : state = initial := by
  apply Prod.ext
  · funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [state,convert,x,y,z,initial,scale,Data.epoch,Data.positions]
  · funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [state,convert,vx,vy,vz,initial,scale,Data.epoch,Data.velocities]

end K47.Table7
end
end
