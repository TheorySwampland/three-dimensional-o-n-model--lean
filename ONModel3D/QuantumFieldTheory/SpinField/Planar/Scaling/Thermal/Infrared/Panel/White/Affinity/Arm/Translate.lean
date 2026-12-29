module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge

/-! The recentering of the bonds and the two crossings is purely geometric. For the spin integral, translate the free volume with its actual coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm

open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Arm (BondState)
open Equator.Window.Ramp.Budget.Trial.Affinity.Arm (Bad)
open Length (in_band)
open Classical

open Equator.Window.Ramp.Budget.Trial.Affinity.Arm (bonds centered_double)
open ContactGrid (aligned_exterior)

variable {A : Finset Site} {x : Site} {ω : BondState (move x A)}

theorem centered_kernel (β : Length.Band) (σ : SpinConfiguration 2) :
    kernel β (Equator.Window.Ramp.Budget.Trial.Affinity.Arm.center x A ω) (shift x σ) = kernel β ω σ := by
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Fintype.prod_equiv (bonds x A) _ _ fun e => ?_
  have he : target (bonds x A e).val = x + target e.val := add_assoc _ _ _
  unfold Exclusion.Delete.Bond.opening
  rw [he]
  rfl

theorem loss_move (β : Length.Band) (x : Site) (Λ A U B : Finset Site) :
    loss β (move x Λ) (move x A) (move x U) (move x B) = loss β Λ A U B := by
  unfold loss
  rw [Finset.sum_filter,Finset.sum_filter]
  refine Fintype.sum_equiv (Equator.Window.Ramp.Budget.Trial.Affinity.Arm.center x A) _ _ fun ω => ?_
  have he : Bad U B (Equator.Window.Ramp.Budget.Trial.Affinity.Arm.center x A ω) ↔ Bad (move x U) (move x B) ω :=
    forall_congr' fun _ => centered_double
  simp only [he,Rewire.probability,XY.freeLaw,aligned_exterior]
  congr 1
  have hm := (Exclusion.Delete.Single.continuous_likelihood (fun _ => (β:ℝ))
    (Equator.Window.Ramp.Budget.Trial.Affinity.Arm.center x A ω)).measurable
  have hw := XY.translate_free_volume (N := 2) β x Λ (exterior 0)
  rw [show shift x (exterior (N := 2) 0) = exterior 0 from rfl] at hw
  rw [← hw,StatisticalMechanics.translate,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_shift x).measurable.aemeasurable hm.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun σ => (centered_kernel β σ).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Affinity.Arm
end
