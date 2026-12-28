module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Ratio
public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Definition
import Mathlib.Tactic

/-! Changing the total axial field by reweighting the scalar radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open Shape (Phi Phi_pos)
open PhaseDiagram (PeriodicConfig torusMean torusLaw continuous_torusMean)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor fieldFactor_pos)
open Angle (delta)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]

abbrev law (N : ℕ+) (β : ℝ) (p : Site →+ T) (H : ℝ) :=
  (fieldLaw β p (0 : Fin N) (H / Fintype.card T)).toMeasure

theorem law_zero (N : ℕ+) (β : ℝ) (p : Site →+ T) :
    law N β p 0 = (torusLaw N β p).toMeasure := by
  simp only [law, fieldLaw, ProbabilityMeasure.coe_mk, zero_div, zero_mul]
  exact tilted_zero _

def Z (N : ℕ+) (β : ℝ) (p : Site →+ T) (H : ℝ) :=
  fieldFactor β p (0 : Fin N) (H / Fintype.card T)

def normal (N : ℕ+) (β : ℝ) (p : Site →+ T) (H K x : ℝ) :=
  Real.exp (-delta N H K x) * Z N β p K / Z N β p H

theorem Z_pos (N : ℕ+) (β : ℝ) (p : Site →+ T) (H : ℝ) : 0 < Z N β p H :=
  fieldFactor_pos _ _ _ _

theorem radial (N : ℕ+) (β : ℝ) (p : Site →+ T) (H : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ σ, f ‖torusMean σ‖ ∂law N β p H) =
      (∫ σ, f ‖torusMean σ‖ * Phi N (H * ‖torusMean σ‖)
        ∂(torusLaw N β p).toMeasure) / Z N β p H := by
  have hv : (0 : ℝ) < Fintype.card T := by positivity
  rw [law, Shape.field_radial _ _ _ _ hf]
  simp only [div_mul_cancel₀ _ hv.ne']
  rfl

theorem continuous_weight (N : ℕ+) (H K x : ℝ) : Continuous (Angle.weight N H K x) := by
  have h (a : ℝ) : Continuous fun y => Real.log (Phi N (a*y)) :=
    ((Shape.continuous_Phi _).comp (continuous_const.mul continuous_id')).log
      fun _ => (Phi_pos _ _).ne'
  exact (((h K).sub (h H)).sub continuous_const).rexp

theorem weight_mul (N : ℕ+) (H K x y : ℝ) :
    Angle.weight N H K x y * Phi N (H*y) = Real.exp (-delta N H K x) * Phi N (K*y) := by
  rw [Angle.weight, sub_eq_add_neg, Real.exp_add, delta, Real.exp_sub, Real.exp_log (Phi_pos _ _),
    Real.exp_log (Phi_pos _ _), mul_right_comm, div_mul_cancel₀ _ (Phi_pos _ _).ne', mul_comm]

theorem transfer (N : ℕ+) (β : ℝ) (p : Site →+ T) (H K x : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ σ, f ‖torusMean σ‖ * Angle.weight N H K x ‖torusMean σ‖ ∂law N β p H) =
      normal N β p H K x * ∫ σ, f ‖torusMean σ‖ ∂law N β p K := by
  rw [radial _ _ _ _ (f := fun y => f y * Angle.weight N H K x y) (hf.mul (continuous_weight N H K x)), radial _ _ _ _ hf, normal]
  simp only [mul_assoc, weight_mul, mul_left_comm _ (Real.exp _) (Phi _ _)]
  rw [integral_const_mul]
  field_simp [(Z_pos N β p K).ne', (Z_pos N β p H).ne']

theorem integral_weight (N : ℕ+) (β : ℝ) (p : Site →+ T) (H K x : ℝ) :
    (∫ σ, Angle.weight N H K x ‖torusMean σ‖ ∂law N β p H) = normal N β p H K x := by
  simpa using transfer N β p H K x (continuous_const (y := (1 : ℝ)))


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
