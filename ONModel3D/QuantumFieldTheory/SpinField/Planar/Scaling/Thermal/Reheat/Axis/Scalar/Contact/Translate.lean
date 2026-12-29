module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Observed
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Rate

/-! Translate the local scalar test, its Gibbs projection, and its
pairings with products of spin coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open MeasureTheory StatisticalMechanics PhaseDiagram

local notation "Ω" => SpinConfiguration 2

def transport (o : Site) (W : Ω → ℝ) (σ : Ω) : ℝ := W (shift o σ)

variable {T : Finset Site} {W : Ω → ℝ}

theorem ScalarTest.transport (hW : ScalarTest T W) (o : Site) :
    ScalarTest (move o T) (Contact.transport o W) := by
  refine ⟨hW.continuous.comp (continuous_shift o),?_,?_⟩
  · intro U σ
    exact hW.invariant U (shift o σ)
  · intro σ τ he
    exact hW.support fun x hx => he (o + x) ((mem_move o x).mpr hx)

theorem project_transport (b : Length.Band) (o : Site) (hW : Continuous W) (σ : Ω) :
    project b (move o T) (transport o W) σ = project b T W (shift o σ) := by
  let F : C(Ω,ℝ) := ⟨W,hW⟩
  let G := F.comp ⟨shift o,continuous_shift o⟩
  change (∫ τ, G τ ∂(updateLaw b (move o T) σ).toMeasure) =
    ∫ τ, F τ ∂(updateLaw b T (shift o σ)).toMeasure
  rw [integral_updateLaw,integral_updateLaw]
  exact (resample_shift b o T F σ).symm

theorem project_transport_sq (b : Length.Band) (o : Site) (hW : Continuous W) :
    (∫ σ, (project b (move o T) (transport o W) σ)^2 ∂(XY.freeState b).toMeasure) =
      ∫ σ, (project b T W σ)^2 ∂(XY.freeState b).toMeasure := by
  have hc : Continuous (fun σ => (project b T W σ)^2) := (project_continuous b T hW).pow 2
  simp_rw [project_transport b o hW]
  exact Stiffness.Stem.integral_shift (Length.input b).reflected.stationary o hc.measurable

theorem transport_product (b : Length.Band) (o : Site) (hW : Continuous W)
    {m : ℕ} (l : Fin m → Fin 2) (y : Fin m → Site) :
    (∫ σ, transport o W σ * (∏ j, (σ (y j)).val (l j)) ∂(XY.freeState b).toMeasure) =
      ∫ σ, W σ * (∏ j, (σ (y j - o)).val (l j)) ∂(XY.freeState b).toMeasure := by
  let F (σ : Ω) := W σ * (∏ j, (σ (y j - o)).val (l j))
  have hc : Continuous F := hW.mul (continuous_finsetProd _ fun j _ =>
    (EuclideanSpace.proj (𝕜 := ℝ) (l j)).continuous.comp (continuous_spin 2 (y j - o)))
  calc
    _ = ∫ σ, F (shift o σ) ∂(XY.freeState b).toMeasure := by
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      have he (x : Site) : o + (x - o) = x := by abel
      simp only [F,transport,shift,he]
    _ = _ := Stiffness.Stem.integral_shift (Length.input b).reflected.stationary o hc.measurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end
