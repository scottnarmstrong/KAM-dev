/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalTrace
public import SJSUFull.Analysis.Conversion
public import SJSUFull.Analysis.SpatialData
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Initial points and gravitational parameters on the three fixed grids. -/
public section
noncomputable section
namespace SJSURational
open SJSUAnalysis SJSUAnalysis.Orbital

namespace Planar
open PlanarModel
@[expose] def limits : Limits := ⟨1/2^160,1/2^125,2/10^34,15/10^38,4/10^19,5/10^34,11/10^17,132⟩
@[expose] def primary : ℚ := 57697771968001532410172269982053284731643835879416/2^160
@[expose] def coeff : Ratios := three
  (1395421454359699355236462166807131316178308733/2^160)
      (417750932494184055510557333919189086653117777/2^160)
      (63812728183446124399693176727058357456362995/2^160)
@[expose] def field : (Fin 3 → Fin 2 → ℚ) × (Fin 3 → Fin 2 → ℚ) :=
  (three
    (fun k ↦
      if k = 0 then
        (-7865190922737190399882293097408352329513980048005/2^160)
      else (-1282401102443514524268308832194699067788151616484/2^160))
    (fun k ↦
      if k = 0 then
        (11484071223205951164643549804583824089060390697810/2^160)
      else (7168193877739647429803272080862057025797763011895/2^160))
    (fun k ↦
      if k = 0 then
        (-26699011336645504931317867781064281142611265029121/2^160)
      else (-1775919671172378625744554097849724690735215990489/2^160)),
   three
    (fun k ↦
      if k = 0 then
        (600705266664877882871670849437318766096034310843/2^160)
      else (-3791569244402732127420164530150891598145038013230/2^160))
    (fun k ↦
      if k = 0 then
        (-1738627410610578603353967015343003295610492850978/2^160)
      else (2515614173504912606172453155835099703254941970932/2^160))
    (fun k ↦
      if k = 0 then
        (124242078286475837873828439260822426500551609382/2^160)
      else (-2196003014358806282518797981809782817346905529213/2^160)))

@[expose] def epoch : Point 2 :=
  fun i ↦ if i.1 = 0 then field.1 i.2.1 i.2.2 else field.2 i.2.1 i.2.2

theorem starting : readPoint epoch = stored := by
  apply Prod.ext
  all_goals funext i j
  all_goals fin_cases i <;> fin_cases j <;> norm_num [readPoint,epoch,field,stored,three]

theorem accurate : ‖center-readPoint epoch‖ ≤ 1/2^160 := by
  rw [starting]
  exact initial

theorem close : Basics limits primary (l^2) := by
  refine ⟨?_,masses.gm,?_,?_,?_⟩
  · simpa [primary,limits] using gm_close
  all_goals norm_num [limits]

theorem tolerance : realLimits limits = planarTolerance := by
  norm_num [realLimits,limits,planarTolerance]

theorem gravitation : MassTest (l^2) c (ratios coeff) (realLimits limits) := by
  rw [tolerance]
  apply solarMassTest solar <;> intro i <;> fin_cases i <;>
    norm_num [ratios,coeff,c,three,planarTolerance,abs_le]

end Planar

namespace Spatial
open SpatialModel
@[expose] def limits : Limits := ⟨1/2^160,1/2^125,2/10^34,15/10^38,4/10^19,5/10^34,23/10^17,198⟩
@[expose] def primary : ℚ := 57695592601341313340105786235338272157828894594033/2^160
@[expose] def coeff : Ratios := three
  (1395429939689692375098744099844145043428133380/2^160)
      (417822374830387199503735316060112330681688918/2^160)
      (63812809587195493639773171483630587645943146/2^160)
@[expose] def field : (Fin 3 → Fin 3 → ℚ) × (Fin 3 → Fin 3 → ℚ) :=
  (three
    (fun k ↦
      if k = 0 then
        (-7869030675007592176405222446019038767188069048843/2^160)
      else if k = 1 then
        (-1245481728390847629941497416830306574256606677941/2^160)
      else (181417492535296743649579377092695784632817915586/2^160))
    (fun k ↦
      if k = 0 then
        (11531084466521572922390890269624142122677078841404/2^160)
      else if k = 1 then
        (7068392147068929851227452844155165443910567962629/2^160)
      else (-582024709216811048432691351608578959087463565015/2^160))
    (fun k ↦
      if k = 0 then
        (-26701497614130129293926991373415472280200040695754/2^160)
      else if k = 1 then
        (-1704652042239757845545977918425668720564559487694/2^160)
      else (340228222657195963408194471846165263741602556021/2^160)),
   three
    (fun k ↦
      if k = 0 then
        (583118836345555307225244412940543746145302986927/2^160)
      else if k = 1 then
        (-3794311503656405516563896190236038263863137632922/2^160)
      else (2537953362216611230602026145557213472743814199/2^160))
    (fun k ↦
      if k = 0 then
        (-1717387254865291342536511485205478259554327041681/2^160)
      else if k = 1 then
        (2530042367132570381273934805146989292749685235089/2^160)
      else (23928974957429170484754474150790681083534777014/2^160))
    (fun k ↦
      if k = 0 then
        (118262372120944445750839478391293921198283424290/2^160)
      else if k = 1 then
        (-2196309453235480512084507061880071303465769362658/2^160)
      else (-9681081092373134195999702601889706754005014149/2^160)))

@[expose] def epoch : Point 3 :=
  fun i ↦ if i.1 = 0 then field.1 i.2.1 i.2.2 else field.2 i.2.1 i.2.2

theorem starting : readPoint epoch = stored := by
  apply Prod.ext
  all_goals funext i j
  all_goals fin_cases i <;> fin_cases j <;> norm_num [readPoint,epoch,field,stored,three]

theorem accurate : ‖center-readPoint epoch‖ ≤ 1/2^160 := by
  rw [starting]
  exact initial

theorem close : Basics limits primary (l^2) := by
  refine ⟨?_,masses.gm,?_,?_,?_⟩
  · rw [l_sq]; norm_num [κ,limits,primary,abs_le]
  all_goals norm_num [limits]

theorem tolerance : realLimits limits = spatialTolerance := by
  norm_num [realLimits,limits,spatialTolerance]

theorem gravitation : MassTest (l^2) c (ratios coeff) (realLimits limits) := by
  rw [tolerance]
  apply solarMassTest solar <;> intro i <;> fin_cases i <;>
    norm_num [ratios,coeff,c,three,spatialTolerance,abs_le]

end Spatial

namespace Ten
open PlanarModel
@[expose] def limits : Limits := ⟨1/2^160,1/2^127,9/10^39,6/10^42,14/10^22,4/10^42,6/10^19,132⟩
@[expose] def primary : ℚ := 57697771968001532410172269982053284731643835879416/2^160
@[expose] def coeff : Ratios := three
  (1395421454359699355236462166807131316178308733/2^160)
      (417750932494184055510557333919189086653117777/2^160)
      (63812728183446124399693176727058357456362995/2^160)
@[expose] def field : (Fin 3 → Fin 2 → ℚ) × (Fin 3 → Fin 2 → ℚ) :=
  (three
    (fun k ↦
      if k = 0 then
        (-7865190922737190399882293097408352329513980048005/2^160)
      else (-1282401102443514524268308832194699067788151616484/2^160))
    (fun k ↦
      if k = 0 then
        (11484071223205951164643549804583824089060390697810/2^160)
      else (7168193877739647429803272080862057025797763011895/2^160))
    (fun k ↦
      if k = 0 then
        (-26699011336645504931317867781064281142611265029121/2^160)
      else (-1775919671172378625744554097849724690735215990489/2^160)),
   three
    (fun k ↦
      if k = 0 then
        (600705266664877882871670849437318766096034310843/2^160)
      else (-3791569244402732127420164530150891598145038013230/2^160))
    (fun k ↦
      if k = 0 then
        (-1738627410610578603353967015343003295610492850978/2^160)
      else (2515614173504912606172453155835099703254941970932/2^160))
    (fun k ↦
      if k = 0 then
        (124242078286475837873828439260822426500551609382/2^160)
      else (-2196003014358806282518797981809782817346905529213/2^160)))

@[expose] def epoch : Point 2 :=
  fun i ↦ if i.1 = 0 then field.1 i.2.1 i.2.2 else field.2 i.2.1 i.2.2

theorem starting : readPoint epoch = stored := by
  apply Prod.ext
  all_goals funext i j
  all_goals fin_cases i <;> fin_cases j <;> norm_num [readPoint,epoch,field,stored,three]

theorem accurate : ‖center-readPoint epoch‖ ≤ 1/2^160 := by
  rw [starting]
  exact initial

theorem close : Basics limits primary (l^2) := by
  refine ⟨?_,masses.gm,?_,?_,?_⟩
  · simpa [primary,limits] using gm_close
  all_goals norm_num [limits]

theorem tolerance : realLimits limits = tenMillionTolerance := by
  norm_num [realLimits,limits,tenMillionTolerance]

theorem gravitation : MassTest (l^2) c (ratios coeff) (realLimits limits) := by
  rw [tolerance]
  apply solarMassTest solar <;> intro i <;> fin_cases i <;>
    norm_num [ratios,coeff,c,three,tenMillionTolerance,abs_le]

end Ten

namespace Billion
open PlanarModel
@[expose] def limits : Limits := ⟨1/2^224,1/2^167,13/10^48,11/10^51,1/10^25,5/10^51,7/10^23,132⟩
@[expose] def primary : ℚ :=
  1064336033116977360981757713812511355497786524235051609191778116714645/2^224
@[expose] def coeff : Ratios := three
  (25740982443536947639212124911820376733425767216025676567260967150/2^224)
      (7706144538273728682197231695589432806527695990436064736631016221/2^224)
      (1177137065445223276388793732825144617584137279189894611142463131/2^224)
@[expose] def field : (Fin 3 → Fin 2 → ℚ) × (Fin 3 → Fin 2 → ℚ) :=
  (three
    (fun k ↦
      if k = 0 then
        (-145087164042596426875077894683802502272209496228488679155653700175922/2^224)
      else (-23656124936618497142434817891435166360210532601181232045683539901355/2^224))
    (fun k ↦
      if k = 0 then
        (211843722778732780999400728865076878074368322833746686111504486798809/2^224)
      else (132229837933394931412584666074735685438286248172068015667448282474368/2^224))
    (fun k ↦
      if k = 0 then
        (-492509829148169602433399287612497751893198515803586999833333616992073/2^224)
      else (-32759935669583291048331788384998178546830297864384883253985760841267/2^224)),
   three
    (fun k ↦
      if k = 0 then
        (11081056317896451955833557493698988105332036493532053631083757581697/2^224)
      else (-69942107489245501381036458363071885037101923622208097437943822577828/2^224))
    (fun k ↦
      if k = 0 then
        (-32072014883069674051341040556020876421069650698083460393866073597121/2^224)
      else (46404890846841498356337598591919706527789254434209242362843750665056/2^224))
    (fun k ↦
      if k = 0 then
        (2291861821336406325780121125461745570338802929807464081561074067556/2^224)
      else (-40509105590971621174987962383626138657681941158561773427469164426671/2^224)))

@[expose] def epoch : Point 2 :=
  fun i ↦ if i.1 = 0 then field.1 i.2.1 i.2.2 else field.2 i.2.1 i.2.2

theorem starting : readPoint epoch = stored224 := by
  apply Prod.ext
  all_goals funext i j
  all_goals fin_cases i <;> fin_cases j <;> norm_num [readPoint,epoch,field,stored224,three]

theorem accurate : ‖center-readPoint epoch‖ ≤ 1/2^224 := by
  rw [starting]
  exact initial224

theorem close : Basics limits primary (l^2) := by
  refine ⟨?_,masses.gm,?_,?_,?_⟩
  · simpa [primary,limits] using gm_close224
  all_goals norm_num [limits]

theorem tolerance : realLimits limits = billionTolerance := by
  norm_num [realLimits,limits,billionTolerance]

theorem gravitation : MassTest (l^2) c (ratios coeff) (realLimits limits) := by
  rw [tolerance]
  apply solarMassTest solar <;> intro i <;> fin_cases i <;>
    norm_num [ratios,coeff,c,three,billionTolerance,abs_le]

end Billion

end SJSURational
end
