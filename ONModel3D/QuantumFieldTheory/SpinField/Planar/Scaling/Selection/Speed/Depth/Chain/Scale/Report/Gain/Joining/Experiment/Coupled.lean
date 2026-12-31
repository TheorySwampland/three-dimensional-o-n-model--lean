module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Deviation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer.Square

/-! Use a single realization of the true spins and the field for the whole
finite product. The error is measured separately for each factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference
local notation "Check" => Stress.Fixed.Gap.Report.Test
open scoped Classical Topology BoundedContinuousFunction

namespace Reading

variable {X : Type} [MeasurableSpace X] {I : Type} [Fintype I]

open Recovery.Separation.Transfer (Vanishes)
variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : ProbabilityMeasure Y} {ν : ProbabilityMeasure Z}
    {ρ : ProbabilityMeasure X} {π : ℕ → X → Y} {G : X → Z}

private theorem transfer {p : X → Y} (h : MeasurePreserving p ρ.toMeasure μ.toMeasure)
    {f : I → Y → ℝ} (hf : ∀ i, Check (f i) 1) :
    (∫ y, ∏ i, f i y ∂μ.toMeasure) = ∫ x, ∏ i, f i (p x) ∂ρ.toMeasure := by
  rw [← h.map_eq,integral_map h.measurable.aemeasurable
    (Finset.measurable_fun_prod _ fun i _ => (hf i).1).aestronglyMeasurable]

theorem product {f : I → ℕ → Y → ℝ} {g : I → Z → ℝ}
    (hπ : ∀ n, MeasurePreserving (π n) ρ.toMeasure μ.toMeasure)
    (hG : MeasurePreserving G ρ.toMeasure ν.toMeasure)
    (hf : ∀ i n, Check (f i n) 1) (hg : ∀ i, Check (g i) 1)
    (hc : ∀ i, Vanishes ρ.toMeasure (fun n x => f i n (π n x) - g i (G x))) :
    Tendsto (fun n => ∫ y, ∏ i, f i n y ∂μ.toMeasure) atTop
      (𝓝 (∫ z, ∏ i, g i z ∂ν.toMeasure)) := by
  have ht := tendsto_finsetSum univ (fun i _ => (hc i).2)
  rw [sum_const_zero] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq,transfer (hπ n) (fun i => hf i n),transfer hG hg]
  exact (deviation ρ (fun i => (hf i n).comp (hπ n).measurable)
    (fun i => (hg i).comp hG.measurable)).trans_lt hn

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
