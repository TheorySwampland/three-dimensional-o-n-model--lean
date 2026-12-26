module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Definition
import UniqueCFT.Conformal.LowOrderInversion
import Mathlib.MeasureTheory.Constructions.Pi

/-! Express the magnetic covariance on two-point configurations.
The chord formula also gives covariance of the power kernel on
the diagonal, since only the distances to the pole are divided out. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Interaction Collision MeasureTheory QFTInfra.Foundation
open UniqueCFT.Kelvin (positions)

theorem covariance_two {μ : FieldLaw 2} {Δ : ℝ} (hu : UnitCovariance μ Δ)
    (f : Fin 2 → RealTest) :
    moment μ [f 0] [f 1] =
      (integrate (fun x : Config 2 2 => powerKernel Δ (x 0) (x 1)) f : ℂ) := by
  let K (p : Point 2 × Point 2) := powerKernel Δ p.1 p.2 * f 0 p.1 * f 1 p.2
  have he : (∫ x : Config 2 2, K (x 0, x 1)) = ∫ p, K p :=
    (volume_preserving_finTwoArrow (Point 2)).integral_comp' K
  rw [moment_singleton, (hu (f 0) (f 1)).2]
  change (↑(∫ p, K p) : ℂ) = _
  rw [← he]
  simp only [integrate, K, Fin.prod_univ_two, mul_assoc]

theorem power_positions (Δ : ℝ) {x : Config 2 2} (hx : Away x) :
    powerKernel Δ (positions x 0) (positions x 1) =
      weight Δ x * powerKernel Δ (x 0) (x 1) := by
  have h : radius (positions x 0 - positions x 1) =
      radius (x 0 - x 1) / (radius (x 0) * radius (x 1)) :=
    UniqueCFT.radius_sub_inversion (hx 0) (hx 1)
  have h₀ : 0 ≤ radius (x 0) := Real.sqrt_nonneg _
  have h₁ : 0 ≤ radius (x 1) := Real.sqrt_nonneg _
  have hxy : 0 ≤ radius (x 0 - x 1) := Real.sqrt_nonneg _
  rw [powerKernel, h, Real.div_rpow hxy (mul_nonneg h₀ h₁), neg_mul,
    Real.rpow_neg (mul_nonneg h₀ h₁), div_inv_eq_mul, Real.mul_rpow h₀ h₁,
    weight, Fin.prod_univ_two, powerKernel, neg_mul, mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
