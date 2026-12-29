module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Partition

/-! # Reflection positivity bounds each untruncated record from below -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open Filter MeasureTheory Set
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open CenterPlane
open Stiffness.Markov (level lower upper given mirror reindex)

variable {s t u : Finset Bit} {ν : ProbabilityMeasure (SpinConfiguration 2)}

open LayerBridge.Surface

theorem reduction_lower {x y : Row s} {F : Config → ℝ}
    (hc : Continuous F) (hd : DependsOn F (lower 0 0)) (hw : Ratio x y F)
    (n : ℕ) (h : Updates betaChi (area s) (sample n)) (ht : Disjoint s t) :
    (∫ σ in hit x, F σ ∂(sample n).toMeasure) ≤
      reduction (data (sample n)) s t x y := by
  rw [reduction_apply,decompose x t (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [entry,entry,hw h ht z]
  exact positive n hc hd ((observed_hit x).inter (observed_hit z))

theorem lower_entry {x y : Row s} {F : Config → ℝ}
    (hc : Continuous F) (hd : DependsOn F (lower 0 0)) (hw : Ratio x y F) :
    ∀ᶠ n in atTop, (∫ σ in hit x, F σ ∂(sample n).toMeasure) ≤
      localState (data (sample n)) s x y := by
  filter_upwards [sample_updates s] with n hn
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_reduction_apply _ _ _) (.of_forall fun _ =>
      reduction_lower hc hd hw n hn disjoint_sdiff_self_right)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
