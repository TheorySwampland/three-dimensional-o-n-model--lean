module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Graph

/-!
# The free-state upper bound for the transverse kernel
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {Ω : Finset Site}

open LayerBridge.Twist (graphWeight edgeCharge)
open NonGaussian.Threshold (betaChi_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {L : ↥(incidentBonds Ω) → ℝ} {H : Site → ℝ}

theorem induced_angle (β : ℝ) (o : ↥Ω) :
    induced β o Ω = XY.angleWeight (XY.bondCharge Ω) (XY.freeCoupling β Ω Ω) 1 := by
  funext z
  obtain ⟨η, rfl⟩ := (XY.points ↥Ω).surjective z
  rw [induced_weight β o (Finset.Subset.refl Ω), XY.free_weight β (Finset.Subset.refl Ω)]

theorem real_div_free (hν : IsFreeBoundaryState betaChi ν) (o : ↥Ω) (i j : ↥Ω) :
    Twist.average (induced betaChi o Ω) (fun z => XY.re (z i / z j)) ≤
      twoPoint ν (j.val - i.val) := by
  have he := Scaling.Thermal.Dose.pair_free_le betaChi_pos.le i.property j.property
  rw [Scaling.Thermal.Dose.pair_charge _ i j,
    XY.readings_free betaChi (Finset.Subset.refl Ω) (Finset.Subset.refl Ω)] at he
  rw [induced_angle, Threshold.twoPoint_eq, free_unique hν Threshold.free_at_chi]
  simp only [XY.realTest, ContinuousMap.coe_mk, mul_one] at he
  exact he

theorem K_le_free (hν : IsFreeBoundaryState betaChi ν) (o : ↥Ω)
    (hL : 0 ≤ L) (hle : L ≤ XY.freeCoupling betaChi Ω Ω) (hH : 0 ≤ H)
    (i j : ↥Ω) :
    K (graphWeight (first o) (last o) L) H i j ≤ twoPoint ν (j.val - i.val) := by
  refine (K_anti _ _ hL le_rfl hH i j).trans ((K_le_pair _ _ hL i j).trans ?_)
  refine le_trans ?_ (real_div_free hν o i j)
  have he := XY.comparison (edgeCharge (first o) (last o)) hL hle 1
    (XY.evaluation i / XY.evaluation j) 1
  rw [induced, Twist.graphWeight_eq, Twist.graphWeight_eq]
  simp only [XY.realTest, ContinuousMap.coe_mk, mul_one] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose
end
