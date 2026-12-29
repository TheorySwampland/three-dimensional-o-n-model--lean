module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Power
import Mathlib.Tactic.Ring

/-! A product bound for the middle readings controls all even moments of the sandwich. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical MeasureTheory
open Recovery.Plane (space)
open scoped InnerProductSpace ComplexConjugate

theorem norm_le_of_sandwich_pairs {μ : FieldLaw 2} {H B : space μ →L[ℂ] space μ} {R : ℝ}
    (hH : IsSelfAdjoint H) (hB : IsSelfAdjoint B) (hR : 0 ≤ R)
    {p : ℕ → Field 2 → ℝ} {v : ℕ → Field 2 → Field 2}
    (hv : ∀ n, MeasurePreserving (v n) μ.toMeasure μ.toMeasure)
    (hp : ∀ n, Integrable (fun ω => |p n ω|) μ.toMeasure)
    (hbound : ∀ n, ∫ ω, |p n ω| ∂μ.toMeasure ≤ R ^ n)
    (hpair : ∀ (n : ℕ) (f : space μ),
      ⟪f, ((H * B * H) ^ n) f⟫_ℂ = ∫ ω, conj (f.val ω) * (p n ω : ℂ) * f.val (v n ω) ∂μ.toMeasure) :
    ‖H * B * H‖ ≤ R := by
  refine norm_le_of_even_moment (sandwich_selfAdjoint hH hB) (bounded_plane_dense μ) hR ?_
  rintro f ⟨C,hC,hf⟩
  refine ⟨C^2, sq_nonneg _, fun n => ?_⟩
  calc
    (⟪f, ((H * B * H) ^ (2*n)) f⟫_ℂ).re ≤ ‖⟪f, ((H * B * H) ^ (2*n)) f⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ∫ ω, C^2 * |p (2*n) ω| ∂μ.toMeasure := by
      rw [hpair]
      refine norm_integral_le_of_norm_le ((hp (2*n)).const_mul _) ?_
      filter_upwards [hf, (hv (2*n)).quasiMeasurePreserving.ae hf] with ω h₁ h₂
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      have hm := mul_le_mul (mul_le_mul_of_nonneg_right h₁ (abs_nonneg (p (2*n) ω))) h₂
        (norm_nonneg _) (mul_nonneg hC (abs_nonneg (p (2*n) ω)))
      exact hm.trans_eq (by ring)
    _ ≤ C^2 * R ^ (2*n) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hbound _) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
