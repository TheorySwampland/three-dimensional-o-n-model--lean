module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Control

/-! The reflected error of two local stress readings is controlled by
their difference after a single Gibbs projection. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian.Harmonic.Pair (axisPoint)
open Stress.Fixed.Construction.Mesh.Grid (sq_average_le)

local notation "Ω" => SpinConfiguration 2

private theorem norm_two_sq {μ : Measure Ω} {W : Ω → ℝ} (hw : Continuous W) :
    lpNorm W 2 μ ^ 2 = ∫ σ, (W σ)^2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hw.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]
  rw [← Real.sqrt_eq_rpow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

theorem project_two (d : Length.Band) (D : Finset Site) {W : Ω → ℝ} (hw : Continuous W) :
    lpNorm (Contact.project d D W) 2 (XY.freeState d).toMeasure ≤
      lpNorm W 2 (XY.freeState d).toMeasure := by
  let ν := (XY.freeState d).toMeasure
  have hp := Contact.project_continuous d D hw
  have h₂ : Continuous (fun σ => W σ^2) := hw.pow 2
  have hi : Integrable (fun σ => W σ^2) ν :=
    h₂.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hg := XY.freeState_gibbs d
  change lpNorm (Contact.project d D W) 2 ν ≤ lpNorm W 2 ν
  apply (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mp
  rw [norm_two_sq hp,norm_two_sq hw]
  calc
    _ ≤ ∫ σ, Contact.project d D (fun τ => W τ^2) σ ∂ν := by
      refine integral_mono ((hp.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
        (integrable_update_of_gibbs hg D hi) fun σ => ?_
      let ρ := (updateLaw d D σ).toMeasure
      have h₁' : Integrable W ρ := hw.integrable_of_hasCompactSupport (.of_compactSpace _)
      have h₂' : Integrable (fun τ => W τ^2) ρ :=
        h₂.integrable_of_hasCompactSupport (.of_compactSpace _)
      exact sq_average_le h₁' h₂'
    _ = _ := (integral_update_of_gibbs hg D hi).symm

theorem square_approx (b : Length.Band) (a : Spacing)
    (ha : ∀ x ∈ neighborhood (Contact.patch a 1 (axisPoint (-1))), x 0 < 0)
    {X Y : Ω → ℝ} (hx : Contact.ScalarTest (Forecast.domain a) X)
    (hy : Contact.ScalarTest (Forecast.domain a) Y) :
    Plate.Lattice.square b (behind a X - behind a Y) ≤
      lpNorm (Contact.project b (Forecast.domain a) (X-Y)) 2 (XY.freeState b).toMeasure ^ 2 := by
  let o := Collision.cell a (axisPoint (-1))
  let D := Forecast.domain a
  let W := X-Y
  have hw : Contact.ScalarTest D W := ⟨hx.continuous.sub hy.continuous,
    fun U σ => congrArg₂ (· - ·) (hx.invariant U σ) (hy.invariant U σ),
    fun _ _ h => congrArg₂ (· - ·) (hx.support h) (hy.support h)⟩
  have ht := hw.transport o
  have hs : ∀ x ∈ neighborhood (move o D), x 0 < 0 := by
    simpa only [o,D,Contact.patch,Forecast.domain,one_smul] using ha
  change Plate.Lattice.square b (Contact.transport o W) ≤ _
  refine ((Plate.Lattice.square_le_project b hs ht.continuous ht.support).trans_eq
    (Contact.project_transport_sq b o hw.continuous)).trans_eq ?_
  exact (norm_two_sq (Contact.project_continuous b D hw.continuous)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
