module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Definition
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Weak limit of the product of two independent free states, tested
in circle coordinates. The finite volumes grow by inclusion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology

theorem continuous_angles : Continuous angles :=
  (continuous_pi fun x => XY.point.continuous.comp ((continuous_apply x).comp continuous_fst)).prodMk
    (continuous_pi fun x => XY.point.continuous.comp ((continuous_apply x).comp continuous_snd))

theorem continuous_mean {F : Sample Site → ℝ} (hF : Continuous F) :
    Continuous fun ν : State => mean ν F := by
  let G : C(Reflect.Pair,ℝ) := ⟨_,hF.comp continuous_angles⟩
  have hp : Continuous fun ν : State => ν.prod ν :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  exact (ProbabilityMeasure.continuous_integral_continuousMap G).comp hp

theorem tendsto_mean {ν : State} (hν : IsFreeBoundaryState betaChi ν)
    {F : Sample Site → ℝ} (hF : Continuous F) :
    Tendsto (fun Λ => mean (XY.freeLaw betaChi Λ) F) atTop (𝓝 (mean ν F)) := by
  rw [free_unique hν (XY.freeState_free Threshold.betaChi_pos.le)]
  exact ((continuous_mean hF).tendsto _).comp
    (XY.tendsto_freeLaw Threshold.betaChi_pos.le (Ω := id) fun T => eventually_ge_atTop T)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
