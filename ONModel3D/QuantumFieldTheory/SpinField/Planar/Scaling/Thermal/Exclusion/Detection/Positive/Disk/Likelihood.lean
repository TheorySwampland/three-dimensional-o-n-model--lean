module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Relative

/-! Exact finite-window relative entropy between the critical
angular state and the law obtained by redrawing the core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open Split (Mask Core Base Outer separate paste radial density rim trial readings)

variable (S : Mask h)

open InformationTheory
open scoped ENNReal

variable {n : ℕ} (hn : h ≤ n)

def ratio : Test (Patch n) :=
  ⟨fun x => marginal n x / reweighted S hn x,
    (marginal n).continuous.div (reweighted S hn).continuous
      (fun x => (reweighted_pos S hn x).ne')⟩

theorem ratio_pos (x : Config (Patch n)) : 0 < ratio S hn x :=
  div_pos (marginal_pos n _) (reweighted_pos S hn _)

theorem ratio_test (f : Test (Patch n)) :
    (∫ x, f x ∂vacuum.map (coord n)) =
      ∫ x, ratio S hn x * f x ∂(redrawn S).map (coord n) := by
  let g := ratio S hn * f
  change _ = ∫ x, g x ∂(redrawn S).map (coord n)
  rw [integral_map (coord n).continuous.measurable.aemeasurable
    f.continuous.aestronglyMeasurable,integral_map (coord n).continuous.measurable.aemeasurable
    g.continuous.aestronglyMeasurable,law]
  refine Eq.trans ?_ (redrawn_law S hn g).symm
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he := reweighted_pos S hn x
  change f x * marginal n x = (marginal n x / reweighted S hn x * f x) * reweighted S hn x
  field_simp

theorem cost_ratio :
    cost S n = ENNReal.ofReal (∫ σ, Real.log (ratio S hn (coord n σ)) ∂vacuum) := by
  have hm : AEMeasurable (coord n) vacuum := (coord n).continuous.measurable.aemeasurable
  have : IsProbabilityMeasure (vacuum.map (coord n)) := ⟨by
    rw [Measure.map_apply (coord n).continuous.measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩
  have : IsProbabilityMeasure ((redrawn S).map (coord n)) :=
    ⟨by rw [Measure.map_apply (coord n).continuous.measurable MeasurableSet.univ,
      Set.preimage_univ,measure_univ]⟩
  have hc := (ratio S hn).continuous.log (fun x => (ratio_pos S hn x).ne')
  rw [cost,divergence (ratio_pos S hn) (ratio_test S hn),integral_map hm hc.aestronglyMeasurable]

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
