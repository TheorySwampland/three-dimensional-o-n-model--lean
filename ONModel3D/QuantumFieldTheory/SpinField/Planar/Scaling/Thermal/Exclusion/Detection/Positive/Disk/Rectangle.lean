module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Select

/-! The overlap of an interior event with an exterior event on
the vacuum is an ordinary restricted integral over the critical
free Gibbs measure. -/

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

open CenterPlane (observed observed_le)
open Cross.Plane (State value)

theorem restrict_test {s : Set (SpinConfiguration 2)}
    (hs : MeasurableSet[observed 2 (plane 0)] s) (w : State) :
    ⟪restrict hs origin,w⟫_ℝ = ∫ σ in s, value w σ ∂vacuum := by
  have he : ⟪restrict hs origin,w⟫_ℝ = ⟪origin,restrict hs w⟫_ℝ := by
    rw [Disk.pairing,Disk.pairing]
    refine integral_congr_ae ?_
    filter_upwards [restrict_ae hs origin,restrict_ae hs w] with σ ha hb
    rw [ha,hb]
    by_cases hm : σ ∈ s <;> simp [hm]
  rw [he,origin,Disk.test,← integral_indicator (observed_le _ _ _ hs)]
  refine integral_congr_ae ?_
  filter_upwards [restrict_ae hs w] with σ hw
  rw [ContinuousMap.one_apply,one_mul,hw]

structure Rectangle (h : ℕ) where
  inside : Set (Config (Patch h))
  outside : Set (SpinConfiguration 2)
  inner_event : MeasurableSet inside
  outer_event : MeasurableSet[observed 2 (exterior h)] outside

namespace Rectangle

variable (e : Rectangle h)

def first := coord h ⁻¹' e.inside

def both := e.first ∩ e.outside

theorem inner_observed : MeasurableSet[observed 2 (plane 0)] e.first :=
  observed_cell e.inner_event

theorem both_observed : MeasurableSet[observed 2 (plane 0)] e.both :=
  e.inner_observed.inter (exterior_observed e.outer_event)

theorem factor (S : Split.Mask h) :
    restrict e.both_observed origin = restrict (exterior_observed e.outer_event)
      ((Bin.splitEvent S e.inner_event).gate 0 origin) := by
  refine (restrict_inter e.inner_observed (exterior_observed e.outer_event) origin).trans ?_
  exact congrArg _ (restrict_cell S e.inner_event origin)

end Rectangle
end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
