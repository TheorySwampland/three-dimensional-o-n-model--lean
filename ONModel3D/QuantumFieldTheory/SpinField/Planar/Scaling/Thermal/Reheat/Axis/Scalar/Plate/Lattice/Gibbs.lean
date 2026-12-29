module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Project
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Schwarz
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Substitute

/-! An update supported strictly behind the time plane preserves the
reflected square and leaves the projected observable on the same side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice

open MeasureTheory StatisticalMechanics PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Contact

local notation "Ω" => SpinConfiguration 2

variable (b : Length.Band) {T : Finset Site} {W : Ω → ℝ}

theorem negative_project (hT : ∀ x ∈ neighborhood T, x 0 < 0)
    (hW : Continuous W) (hWs : DependsOn W (T : Set Site)) :
    negative (project b T W) :=
  ⟨project_continuous b T hW,neighborhood T,hT,project_depends b T hW hWs⟩

private theorem update_reflected_left {A : Finset Site} {F G : Ω → ℝ}
    (hT : ∀ x ∈ neighborhood T, x 0 < 0) (hA : ∀ x ∈ A, x 0 < 0)
    (hF : Continuous F) (hG : Continuous G) (hGs : DependsOn G (A : Set Site)) :
    (∫ σ, F σ * G (reflect σ) ∂(XY.freeState b).toMeasure) =
      ∫ σ, project b T F σ * G (reflect σ) ∂(XY.freeState b).toMeasure := by
  apply integral_update_mul (XY.freeState_gibbs b) T hF (hG.comp continuous_reflect)
  intro σ η
  apply hGs
  intro x hx
  have hpos : 0 < axisReflection 0 0 x 0 := by
    simpa [axisReflection] using neg_pos.mpr (hA x hx)
  have hxT : axisReflection 0 0 x ∉ T := fun ht =>
    (not_lt_of_ge hpos.le) (hT _ (subset_neighborhood T ht))
  change fillRegion T σ η (axisReflection 0 0 x) = σ (axisReflection 0 0 x)
  rw [fillRegion,dite_eq_right hxT]

theorem square_project_eq (hT : ∀ x ∈ neighborhood T, x 0 < 0)
    (hW : Continuous W) (hWs : DependsOn W (T : Set Site)) :
    square b W = square b (project b T W) := by
  let P := project b T W
  let μ := (XY.freeState b).toMeasure
  have hP : Continuous P := project_continuous b T hW
  have hPs : DependsOn P (neighborhood T : Set Site) := project_depends b T hW hWs
  have hT' (x : Site) (hx : x ∈ T) : x 0 < 0 := hT x (subset_neighborhood T hx)
  change (∫ σ, W σ * W (reflect σ) ∂μ) = ∫ σ, P σ * P (reflect σ) ∂μ
  calc
    _ = ∫ σ, P σ * W (reflect σ) ∂μ :=
      update_reflected_left b hT hT' hW hW hWs
    _ = ∫ σ, P (reflect σ) * W (reflect (reflect σ)) ∂μ :=
      (integral_reflect b (hP.mul (hW.comp continuous_reflect))).symm
    _ = ∫ σ, W σ * P (reflect σ) ∂μ := integral_congr_ae (ae_of_all _ fun σ =>
      (congrArg (fun τ => P (reflect σ) * W τ) (reflect_involutive σ)).trans (mul_comm _ _))
    _ = _ := update_reflected_left b hT hT hW hP hPs

theorem square_le_project (hT : ∀ x ∈ neighborhood T, x 0 < 0)
    (hW : Continuous W) (hWs : DependsOn W (T : Set Site)) :
    square b W ≤ ∫ σ, (project b T W σ)^2 ∂(XY.freeState b).toMeasure := by
  rw [square_project_eq b hT hW hWs]
  exact reflected_le_second b (project_continuous b T hW)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice
end
