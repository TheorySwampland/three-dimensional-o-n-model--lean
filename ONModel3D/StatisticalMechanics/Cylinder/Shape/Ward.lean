module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Radial
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Action
import Mathlib.Tactic

/-! Finite-volume Ward identity for the squared length of the box mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw total continuous_total)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]

theorem total_square (σ : PeriodicConfig N T) :
    ∑ i, total i σ ^ 2 = (Fintype.card T : ℝ)^2 * ‖torusMean σ‖^2 := by
  simp only [total_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]

theorem transverse_square (β : ℝ) (q : Site →+ T) {e i : Fin N} (hi : i ≠ e)
    {h : ℝ} (hh : 0 < h) :
    (∫ σ, total i σ ^ 2 ∂(fieldLaw β q e h).toMeasure) =
      (∫ σ, total e σ ∂(fieldLaw β q e h).toMeasure) / h := by
  have hx := FixedCenter.Large.Response.covariance_total_transverse β q hi hh
  rw [LeeYang.covariance, FixedCenter.Large.Response.mean_transverse_total β q hi hh.ne',
    mul_zero, sub_zero] at hx
  simp only [sq, FixedCenter.Large.Response.integral_fieldLaw_eq_mean,
    FixedCenter.Large.Response.mean_total]
  rw [hx, mul_div_assoc]

theorem radius_identity (β : ℝ) (q : Site →+ T) (e : Fin N) {h : ℝ} (hh : 0 < h) :
    (Fintype.card T : ℝ)^2 * (∫ σ, ‖torusMean σ‖^2 ∂(fieldLaw β q e h).toMeasure) =
      (∫ σ, total e σ ∂(fieldLaw β q e h).toMeasure)^2 +
        variance (total e) (fieldLaw β q e h).toMeasure +
        ((N.val:ℝ) - 1) * ((∫ σ, total e σ ∂(fieldLaw β q e h).toMeasure) / h) := by
  have hi (i : Fin N) : Integrable (fun σ => total i σ ^ 2) (fieldLaw β q e h).toMeasure :=
    FixedCenter.Large.Charge.integrable_of_continuous _ ((continuous_total i T).pow 2)
  have hv := variance_eq_sub (μ := (fieldLaw β q e h).toMeasure)
    ((continuous_total e T).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [← integral_const_mul]
  simp_rw [← total_square, integral_finsetSum _ fun i _ => hi i]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), Finset.sum_congr rfl
    (fun i hi => transverse_square β q (Finset.mem_erase.mp hi).1 hh),
    Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ e),
    Finset.card_univ, Fintype.card_fin, Nat.cast_sub N.pos, Nat.cast_one]
  simp only [Pi.pow_apply] at hv
  linarith only [hv]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
