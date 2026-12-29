module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Approximation
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! A pinning cost compares the free cube of larger radius with the smaller
one, at every coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {β : ℝ}

theorem cube_comparison [Coupling β] {C : ℝ} {r k : ℕ} {X : Observable}
    (hc : Cost β (box (4 * r)) (box r) (cubeWall (4 * r)) C)
    (hC : 0 < C) (hr : 0 < r) (hrk : r ≤ k)
    (hX : IsBoundedObservable X) (hdep : DependsOn X (box r : Set Site)) :
    (∫ σ, |X σ| ∂(freeCube β k).toMeasure) ≤ C * ∫ σ, |X σ| ∂(freeCube β r).toMeasure := by
  have H : Family (box (4 * k)) (fun _ : Unit => box (4 * r)) (fun _ => box r)
      (fun _ => cubeWall (4 * r)) :=
    ⟨fun _ => Critical.Cut.box_subset (by omega), fun _ _ hij => (hij (Subsingleton.elim _ _)).elim,
      fun _ => Critical.Cut.box_subset (by omega), fun _ => Finset.sdiff_subset,
      fun _ => cube_disjoint hr, fun _ => Finset.inter_subset_left.trans (cube_inside (by omega))⟩
  simpa only [Fintype.prod_unique, freeCube] using
    H.bounded_estimate (coupling_pos β).le ⟨0, origin_mem _⟩
      (C := fun _ => C) (F := fun _ => X) (fun _ => hC) (fun _ => hc)
      (fun _ => hX) (fun _ => hdep)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
