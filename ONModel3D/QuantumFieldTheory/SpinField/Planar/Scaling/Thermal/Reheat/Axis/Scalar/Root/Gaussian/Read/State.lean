module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Reference.Finite
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Project
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! The prediction in the full state is bounded by the prediction in the free
cube around the wall, with one constant for all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read

open Critical MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Contact (project project_continuous project_depends)
open Infrared.Panel.White

local notation "Ω" => SpinConfiguration 2

theorem prediction_state : ∃ D : ℝ, 1 ≤ D ∧ ∀ (b : Length.Band) (W : Ω → ℝ) (r : ℕ), 1 ≤ r →
    Continuous W → DependsOn W (box (r-1) : Set Site) →
      (∫ σ, |project b (box (r-1)) W σ| ∂(XY.freeState b).toMeasure) ≤
        D * Volume.prediction b W r := by
  obtain ⟨D,hD,hh⟩ := Stress.Fixed.Construction.WallGate.heatedPinning Current.bounded_twist
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro b W r hr hw hl
  have hb := Length.in_band b.property
  have hd := (Spatial.Reference.dominates_box (o := 0) b hr hD (hh _ hb.1.le hb.2 r hr).1).weaken
    (le_max_right 1 D)
  rw [Tower.centered,Tower.centered] at hd
  refine hd _ (project_continuous b _ hw).abs (fun _ => abs_nonneg _) ?_
  intro σ τ he
  refine congrArg (fun y : ℝ => |y|) (project_depends b _ hw hl fun i hi => he i ?_)
  exact Cut.box_subset (by omega : r-1+1 ≤ r) (Activation.neighborhood_box _ hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read
end
