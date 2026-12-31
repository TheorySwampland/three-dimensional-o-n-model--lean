module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Reciprocal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! The same arbitrary cluster law has stationary translates and predicts each high difference with the required power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Critical NonGaussian Stress.Fixed
open Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing (jump continuous_jump)
open Recovery.Smooth.Exterior
open scoped BoundedContinuousFunction
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {Q : FieldLaw 2} {p : RealTest}

theorem mesh_preserves (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) {n : ℕ} (hn : 0 < n) (x : Site) :
    (law ν S z (reciprocal n hn)).map (Meet.Restart.shift x) = law ν S z (reciprocal n hn) := by
  let Y := liftField S z (reciprocal n hn)
  have hy : Measurable Y := ((lattice_scaled hS z) _).1
  have hx : MeasurePreserving (StatisticalMechanics.shift (n • x)) ν.toMeasure ν.toMeasure :=
    (Threshold.reflected hν).1.stationary _
  have he : Meet.Restart.shift x ∘ Y = Y ∘ StatisticalMechanics.shift (n • x) :=
    funext (whole_cell hS z hn x)
  change (ν.map Y).map (Meet.Restart.shift x) = ν.map Y
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (Meet.Restart.measurable_shift _) hy,he,← Measure.map_map hy hx.measurable,
    hx.map_eq]

theorem cluster_decay (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hq : Q ∈ clusterLaws ν S p) (b : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ D : ℝ, 0 < D ∧ Decay Q b K D := by
  obtain ⟨u,hu,_,hl⟩ := Equator.Law.reciprocal_cluster hν hS hp hq
  refine decay hν Current.bounded_twist hS hu hl (fun x => ?_) b
  have := OrderedPhase.fieldLaw_t2Space 2
  have hc : Continuous (Meet.Restart.shift x) := ((Reference.translate x).precomp ℝ).continuous
  have he : Q.map (Meet.Restart.shift x) = Q := tendsto_nhds_unique_of_eventuallyEq
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl hc) hl
    (.of_forall fun i => mesh_preserves hν hS _ (hu i) x)
  exact ⟨hc.measurable,congrArg ProbabilityMeasure.toMeasure he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
