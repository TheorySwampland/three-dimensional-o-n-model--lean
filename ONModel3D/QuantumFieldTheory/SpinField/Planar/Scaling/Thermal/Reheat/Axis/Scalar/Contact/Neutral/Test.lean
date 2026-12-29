module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Root
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Stabilizer
import Mathlib.Tactic.Ring

/-! A sign-even local scalar only sees the sign-averaged update channel.
Its conditional fluctuation is controlled by that channel's Hellinger loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Neutral

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Exterior
open Equator.Window.Ramp.Budget.Trial.Relay
open Equator.Window.Ramp.Budget.Trial.Relay.Angle

local notation "Ω" => SpinConfiguration 2

variable {b : Length.Band} {A D : Finset Site} {W : Ω → ℝ}

private theorem project_even (hW : Continuous W) (hE : ∀ σ, W (turn (-1) σ) = W σ)
    (σ : Ω) : project b D W (turn (-1) σ) = project b D W σ := by
  unfold project
  rw [turn_rotate,← rotate_updateLaw,rotateLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig (XY.spinMul (-1))).measurable.aemeasurable
      hW.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun τ => (congrArg W (turn_rotate (-1) τ)).symm.trans (hE τ))

private theorem integral_signAverage (hA : A ⊆ D) {f : Pattern 2 A → ℝ}
    (hf : Continuous f) (he : ∀ τ, f (read A τ) = W τ)
    (hW : Continuous W) (hE : ∀ τ, W (turn (-1) τ) = W τ) (σ : Ω) :
    (∫ x, f x * signAverage b (XY.freeState b) D A σ x ∂base (XY.freeState b) A) =
      project b D W σ := by
  let ν := XY.freeState b
  have hν := resamplesWindow_of_gibbs (XY.freeState_gibbs b) A
  have h (τ : Ω) : (∫ x, f x * channel b ν D A τ x ∂base ν A) = project b D W τ := by
    rw [integral_channel hν hA τ hf]
    simp only [he,project]
  have hi (τ : Ω) : Integrable (fun x => f x * channel b ν D A τ x) (base ν A) :=
    (hf.mul (continuous_channel b ν D A τ)).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ = ∫ x, (f x * channel b ν D A σ x + f x * channel b ν D A (turn (-1) σ) x) / 2
        ∂base ν A := integral_congr_ae (ae_of_all _ fun x => by
          change f x * signAverage b ν D A σ x = _
          unfold signAverage
          ring)
    _ = _ := by
      rw [integral_div,integral_add (hi σ) (hi (turn (-1) σ)),h σ,h (turn (-1) σ),
        project_even hW hE σ]
      ring

theorem test_even (hA : A ⊆ D) (hW : Continuous W) (hdep : DependsOn W (A : Set Site))
    (hE : ∀ σ, W (turn (-1) σ) = W σ) (σ : Ω) :
    let ν := XY.freeState b
    |project b D W σ - ∫ τ, W τ ∂ν.toMeasure| ^ 2 ≤
      evenLoss b ν D A σ * (2 * project b D (fun τ => W τ ^ 2) σ +
        4 * ∫ τ, W τ ^ 2 ∂ν.toMeasure) := by
  intro ν
  let f (x : Pattern 2 A) := W (fillRegion A XY.aligned x)
  have hf : Continuous f := hW.comp (continuous_fill A XY.aligned)
  have he (τ : Ω) : f (read A τ) = W τ :=
    hdep (x := fillRegion A XY.aligned (read A τ)) (y := τ)
      fun x hx => by simp [fillRegion,LayerBridge.Exterior.read,show x ∈ A from hx]
  have hm (F : Pattern 2 A → ℝ) (hF : Continuous F) :
      (∫ x, F x ∂base ν A) = ∫ τ, F (read A τ) ∂ν.toMeasure :=
    integral_map (continuous_read A).measurable.aemeasurable hF.aestronglyMeasurable
  have hsign : Continuous (signAverage b ν D A σ) :=
    continuous_curry σ (joint_signAverage b ν D A)
  have hs := loss_test_sq (μ := base ν A) hsign
    (continuous_const (y := (1 : ℝ))) hf (fun x => (signAverage_pos b ν D A σ x).le)
    (fun _ => zero_le_one) (fun _ => one_le_two)
  have hi : (∫ x, f x * signAverage b ν D A σ x ∂base ν A) = project b D W σ :=
    integral_signAverage hA hf he hW hE σ
  have hj : (∫ x, f x ^ 2 * signAverage b ν D A σ x ∂base ν A) =
      project b D (fun τ => W τ ^ 2) σ :=
    integral_signAverage hA (hf.pow 2) (fun τ => congrArg (· ^ 2) (he τ)) (hW.pow 2)
      (fun τ => congrArg (· ^ 2) (hE τ)) σ
  simpa only [mul_one,hi,hj,hm f hf,hm (fun x => f x ^ 2) (hf.pow 2),he,evenLoss] using hs

theorem test (hA : A ⊆ D) (hW : Continuous W) (hdep : DependsOn W (A : Set Site))
    (hInv : ∀ (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) σ, W (rotateConfig U σ) = W σ)
    (σ : Ω) :
    let ν := XY.freeState b
    |project b D W σ - ∫ τ, W τ ∂ν.toMeasure| ^ 2 ≤
      evenLoss b ν D A σ * (2 * project b D (fun τ => W τ ^ 2) σ +
        4 * ∫ τ, W τ ^ 2 ∂ν.toMeasure) :=
  test_even hA hW hdep (fun τ => (congrArg W (turn_rotate (-1) τ)).trans (hInv _ τ)) σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Neutral
end
