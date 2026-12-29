module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Local.Fixed

/-! Exact thermodynamic limit of plane patterns tested against continuous
observations. Only the event has to be local. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open Filter MeasureTheory Set
open StatisticalMechanics LayerBridge.Surface
open NonGaussian (betaChi)
open scoped Topology

variable {D : Finset Site} {ν : ProbabilityMeasure Config} {s : Finset Bit}
    {E : Set Config} {F : Config → ℝ}

private theorem restricted_update (h : Updates betaChi D ν) (he : MeasurableSet E)
    (hf : Continuous F) :
    (∫ σ in E, F σ ∂ν.toMeasure) =
      ∫ σ, ∫ τ in E, F τ ∂(updateLaw betaChi D σ).toMeasure ∂ν.toMeasure := by
  simpa only [integral_indicator he] using
    h.integral ((hf.integrable_of_hasCompactSupport (.of_compactSpace _)).indicator he)

theorem event_limit (hν : IsFreeBoundaryState betaChi ν)
    (he : MeasurableSet[CenterPlane.observed 2 (D : Set Site)] E) (hf : Continuous F) :
    Tendsto (fun n => ∫ σ in E, F σ ∂(sample n).toMeasure) atTop
      (𝓝 (∫ σ in E, F σ ∂ν.toMeasure)) := by
  let g : C(Config, ℝ) := ⟨_, continuous_update_event he hf betaChi⟩
  have ht : Tendsto sample atTop (𝓝 ν) :=
    (isFreeBoundaryState_iff_tendsto _ _ (fun _ => PhaseDiagram.XY.aligned)).mp hν
  have hi := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht (.mkOfCompact g)
  have h : Updates betaChi D ν :=
    (gibbs_iff_specification _ _).mp (free_isGibbs hν) D
  rw [restricted_update h he.1 hf]
  refine hi.congr' ?_
  filter_upwards [eventually_subset_box (neighborhood D)] with n hn
  have hu : Updates betaChi D (sample n) :=
    updates_iff.mpr (integral_resample_of_interior _ hn 0 PhaseDiagram.XY.aligned)
  exact (restricted_update hu he.1 hf).symm

theorem local_limit (hν : IsFreeBoundaryState betaChi ν) (x : Row s) (hc : Continuous F) :
    Tendsto (fun n => ∫ σ in hit x, F σ ∂(sample n).toMeasure) atTop
      (𝓝 (∫ σ in hit x, F σ ∂ν.toMeasure)) :=
  event_limit (D := area s) hν ⟨measurable_hit x, fun _ _ h => agree h x⟩ hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
