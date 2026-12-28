module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Far.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated

/-! # Uniform comparison on a displaced finite cube -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Far

open MeasureTheory Filter ProbabilityTheory
open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

open WallGate (Cost)

variable {X : Observable} {C : ℝ} {x : Site} {Λ : Finset Site} {r : ℕ}

private theorem compare (hr : 1 ≤ r) (hl : move x (box (5*r)) ⊆ Λ) (hC : 0 < C)
    (hc : Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (hX : IsBoundedObservable X) (hd : DependsOn X (box r : Set Site)) :
    (∫ σ, |X (shift x σ)| ∂(law Λ).toMeasure) ≤ C * ∫ σ, |X σ| ∂(freeCube r).toMeasure := by
  let D := move x (box (4*r))
  have hD : D ⊆ Λ := (Finset.map_subset_map.mpr (Cut.box_subset (by omega))).trans hl
  have hx : x ∈ Λ := hD (by simpa only [add_zero] using
    (mem_move x (0:Site)).mpr (Displacement.origin_mem (4*r)))
  have H : WallGate.Family Λ (fun _ : Unit => D) (fun _ => move x (box r))
      (fun _ => move x (cubeWall (4*r))) :=
    ⟨fun _ => hD,fun _ _ h => (h (Subsingleton.elim _ _)).elim,
      fun _ => Finset.map_subset_map.mpr (Cut.box_subset (by omega)),
      fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
      fun _ => (Finset.disjoint_map _).mpr (WallGate.cube_disjoint hr),
      fun _ => Finset.inter_subset_left.trans (WallGate.moved_inside _ (by omega))⟩
  have hm := H.bounded_estimate NonGaussian.Threshold.betaChi_pos.le ⟨x,hx⟩
    (C := fun _ => C) (F := fun _ => X ∘ shift x) (fun _ => hC) (fun _ => hc.move_by x)
    (fun _ => hX.translate x) (fun _ => shift_dependsOn hd x)
  simp only [Fintype.prod_unique,Function.comp_apply] at hm
  refine hm.trans_eq ?_
  exact congrArg (C * ·) (WallGate.shifted_integral hX.1.abs x (box (4*r)))

/-- Bound the second moment by the uniform envelope times the first
absolute prediction in a free cube of fixed relative width. -/
theorem square_le (hr : 1 ≤ r) (hl : move x (box (5*r)) ⊆ Λ) (hC : 0 < C)
    (hc : Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (hX : IsBoundedObservable X) (hd : DependsOn X (box r : Set Site))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ σ, |gibbsAverage (box (r-1)) X σ| ≤ B) :
    (∫ σ, gibbsAverage (move x (box (r-1))) (X ∘ shift x) σ ^ 2 ∂(law Λ).toMeasure)
      ≤ B * (C * prediction X r) := by
  let Y := gibbsAverage (box (r-1)) X
  have hY : IsBoundedObservable Y := hX.gibbsAverage _
  have hy : DependsOn Y (box r : Set Site) :=
    (wall_dependsOn hr hX.1 hd).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  rw [← gibbsAverage_shift hX.1,prediction_wall hX.1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (compare hr hl hC hc hY hy) hB)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun σ => sq_nonneg _)
    (((hY.translate x).integrable _).abs.const_mul B) (.of_forall fun σ => ?_)
  change Y (shift x σ) ^ 2 ≤ B * |Y (shift x σ)|
  rw [← sq_abs,sq]
  exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Far
end
