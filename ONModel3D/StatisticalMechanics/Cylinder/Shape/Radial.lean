module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Rotation
import Mathlib.Tactic

/-! The field law of the mean radius is the zero-field radial law tilted by the one-spin source integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]
open Activation (fieldLaw fieldFactor total)

theorem total_eq (i : Fin N) (σ : PeriodicConfig N T) :
    total i σ = (Fintype.card T : ℝ) * torusMean σ i := by
  have ht : (0:ℝ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  have he : torusMean σ i = (EuclideanSpace.proj i : SpinSpace N →L[ℝ] ℝ) (torusMean σ) := rfl
  rw [he, torusMean, map_smul, map_sum, smul_eq_mul, mul_inv_cancel_left₀ ht.ne']
  rfl

theorem integral_source (N : ℕ+) (β : ℝ) (q : Site →+ T) (h : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ σ, f ‖torusMean σ‖ * Real.exp (h * total 0 σ) ∂(torusLaw N β q).toMeasure) =
      ∫ σ, f ‖torusMean σ‖ * Phi N (h * Fintype.card T * ‖torusMean σ‖)
        ∂(torusLaw N β q).toMeasure := by
  simp_rw [total_eq, ← mul_assoc h (Fintype.card T : ℝ)]
  exact integral_radial N β q _ hf

theorem factor_radial (N : ℕ+) (β : ℝ) (q : Site →+ T) (h : ℝ) :
    fieldFactor β q (0 : Fin N) h =
      ∫ σ, Phi N (h * Fintype.card T * ‖torusMean σ‖) ∂(torusLaw N β q).toMeasure := by
  simpa only [fieldFactor, one_mul] using
    integral_source N β q h (continuous_const (y := (1:ℝ)))

theorem field_radial (N : ℕ+) (β : ℝ) (q : Site →+ T) (h : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ σ, f ‖torusMean σ‖ ∂(fieldLaw β q (0 : Fin N) h).toMeasure) =
      (∫ σ, f ‖torusMean σ‖ * Phi N (h * Fintype.card T * ‖torusMean σ‖)
        ∂(torusLaw N β q).toMeasure) / fieldFactor β q (0 : Fin N) h := by
  rw [Activation.integral_fieldLaw, integral_source N β q h hf]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
