module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Gram.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Base.Signal

/-! The doubled common-angle dipole contributes the sum of two squares.
Combining them with the two-probe and signal terms completes a square
without division by the weight of a charge sector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Gram

open MeasureTheory StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge
open Endpoint.Fold (law)
open Endpoint.Fold.Base

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E) {r : I → ℝ}

theorem center (h0 : 0 ≤ r) (q d : XY.Charge I) :
    (∫ z, density g r (q ^ 2) z * re (d z.1 ^ 2) ∂law I) =
      (Z g r (q*d) ^ 2 + Z g r (q/d) ^ 2) / 2 := by
  have he (z : Sample I) :
      density g r (q ^ 2) z * re (d z.1 ^ 2) =
        (density g r ((q*d) ^ 2) z + density g r ((q/d) ^ 2) z) / 2 := by
    rw [mul_pow, div_pow]
    unfold density
    change _ = (re ((q ^ 2) z.1 * (d ^ 2) z.1) * _ + re ((q ^ 2) z.1 / (d ^ 2) z.1) * _) / 2
    rw [ContinuousMonoidHom.pow_apply d, real_mul, real_div]
    ring
  have hi (p : XY.Charge I) : Integrable (density g r p) (law I) :=
    (continuous_density g r p).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [he]
  rw [integral_div, integral_add (hi _) (hi _), integral_density g h0, integral_density g h0]

theorem bound (L G t Z P M A B : ℝ) (ht : t ^ 2 ≤ 1) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    L * Z ^ 2 ≤ (L + G ^ 2) * Z ^ 2 + t ^ 2 * ((A * B + M * P) / 2) +
      (P ^ 2 + M ^ 2) / 2 / 2 - 2 * G * (t * ((P + M) / 2 * Z)) := by
  rw [← sub_nonneg]
  have e : (L + G ^ 2) * Z ^ 2 + t ^ 2 * ((A * B + M * P) / 2) +
      (P ^ 2 + M ^ 2) / 2 / 2 - 2 * G * (t * ((P + M) / 2 * Z)) - L * Z ^ 2 =
      (G * Z - t * (P + M) / 2) ^ 2 +
      (1 - t ^ 2) * (P ^ 2 + M ^ 2) / 4 + t ^ 2 * (A * B) / 2 := by ring
  rw [e]
  exact add_nonneg (add_nonneg (sq_nonneg _)
    (div_nonneg (mul_nonneg (sub_nonneg.mpr ht) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      (by norm_num))) (div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg ha hb)) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Gram
