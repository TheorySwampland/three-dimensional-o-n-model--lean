module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-! For a nonnegative preparation the one-wall prediction equals the
expectation in the corresponding free cube. Any larger containing
cube costs one more pinning bound, also at nonintegral scale ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Critical.Cut (crossing mem_crossing)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.Visible.Cut (boundary)
open Wall (vacuum)
open scoped Topology
open Stress.Fixed (prediction IsBoundedObservable)
open Stress.Fixed.Construction (freeCube wall_integral prediction_eq_integral cubeWall)

variable {r t : ℕ} {X : Wall.Observable}

theorem prediction_eq (ht : 0 < t) (hx : ∀ σ, 0 ≤ X σ) :
    prediction X t = ∫ σ, X σ ∂(freeCube t).toMeasure := by
  rw [prediction_eq_integral X.continuous.measurable,
    ← wall_integral ht (X.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact integral_congr_ae (.of_forall fun _ => abs_of_nonneg (integral_nonneg hx))

theorem free_le_prediction (ht : Current.BoundedTwist) :
    ∃ C > (0 : ℝ), ∀ {r t : ℕ}, 2 ≤ t → 4 * t ≤ r → ∀ X : Wall.Observable,
      (∀ σ, 0 ≤ X σ) → DependsOn X (box t : Set Site) →
      (∫ σ, X σ ∂free r) ≤ C * prediction X t := by
  obtain ⟨C,hC,h⟩ := cost_inner ht
  refine ⟨C,hC,?_⟩
  intro r t ht' hr X hx hd
  have H : Family (box r) (fun _ : Unit => box (4 * t)) (fun _ => box t)
      (fun _ => cubeWall (4 * t)) :=
    ⟨fun _ => Critical.Cut.box_subset hr, fun _ _ hij => (hij (Subsingleton.elim _ _)).elim,
      fun _ => Critical.Cut.box_subset (by omega), fun _ => Finset.sdiff_subset,
      fun _ => cube_disjoint (by omega), fun _ => Finset.inter_subset_left.trans (cube_inside (by omega))⟩
  have hu := H.bounded_estimate NonGaussian.Threshold.betaChi_pos.le ⟨0, origin_mem _⟩
    (C := fun _ => C) (F := fun _ => X) (fun _ => hC) (fun _ => h _ ht')
    (fun _ => IsBoundedObservable.of_continuous X.continuous) (fun _ => hd)
  rw [prediction_eq (by omega : 0 < t) hx]
  simpa only [Fintype.prod_unique, freeCube, free, abs_of_nonneg (hx _)] using hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source
end
