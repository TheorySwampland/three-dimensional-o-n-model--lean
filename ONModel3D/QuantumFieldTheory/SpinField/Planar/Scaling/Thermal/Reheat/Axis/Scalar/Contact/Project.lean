module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Substitute
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Stabilizer

/-! Project a scalar observable through an actual Gibbs update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Exterior

local notation "Ω" => SpinConfiguration 2

/-- Average a scalar observable inside the update while holding the exterior fixed. -/
def project (b : Length.Band) (T : Finset Site) (W : Ω → ℝ) (σ : Ω) : ℝ :=
  ∫ τ, W τ ∂(updateLaw b T σ).toMeasure

variable (b : Length.Band) (T : Finset Site) {W : Ω → ℝ}

theorem project_continuous (hW : Continuous W) : Continuous (project b T W) :=
  (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨W,hW⟩ : C(Ω, ℝ))).comp (continuous_updateLaw 2 b T)

theorem project_depends (hW : Continuous W) (hdep : DependsOn W (T : Set Site)) :
    DependsOn (project b T W) (neighborhood T : Set Site) :=
  update_depends (β := (b : ℝ)) hW
    (hdep.mono (Finset.coe_subset.mpr (subset_neighborhood T)))

theorem project_invariant (hW : Continuous W)
    (hInv : ∀ (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) σ, W (rotateConfig U σ) = W σ)
    (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (σ : Ω) :
    project b T W (rotateConfig U σ) = project b T W σ := by
  unfold project
  rw [← rotate_updateLaw U b T σ,rotateLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig U).measurable.aemeasurable hW.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ (hInv U))

theorem project_pair (hW : Continuous W) (h0 : (0 : Site) ∉ T) {y : Site} (hy : y ∉ T) :
    (∫ σ, project b T W σ * (σ 0).val 0 * (σ y).val 0 ∂(XY.freeState b).toMeasure) =
      ∫ σ, W σ * (σ 0).val 0 * (σ y).val 0 ∂(XY.freeState b).toMeasure := by
  let H (σ : Ω) := (σ 0).val 0 * (σ y).val 0
  have hspin (x : Site) : Continuous (fun σ : Ω => (σ x).val 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_spin 2 x)
  have hfix (σ : Ω) (η : Pattern 2 T) : H (fillRegion T σ η) = H σ := by
    simp [H,fillRegion,h0,hy]
  have h := integral_update_mul (F := W) (G := H) (XY.freeState_gibbs b) T
    hW ((hspin 0).mul (hspin y)) hfix
  simpa only [project,H,mul_assoc] using h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end
