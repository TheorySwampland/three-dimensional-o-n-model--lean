module

public import ONModel3D.StatisticalMechanics.Cylinder.Truncation.Density

/-! The exponential cutoff absorbs the fourth moment and still leaves a vanishing angular deficit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation

open MeasureTheory Filter Hellinger
open Mehler (Label)
open Restriction (H)
open scoped Topology ComplexConjugate BoundedContinuousFunction

variable {N L : ℕ+} {S : Finset Label} {r R M : ℕ} {ρ β : ℝ}
  {g : H N} {x : Rotor.Field N} {τ : Momentum → ℂ}

open Real

theorem fourth_decay (d C : ℝ) :
    Tendsto (fun R : ℕ => √((R:ℝ)^d * C) / exp R) atTop (𝓝 0) := by
  have hh := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d 2 zero_lt_two).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const C
  rw [zero_mul] at hh
  have he := hh.sqrt
  rw [sqrt_zero] at he
  refine he.congr fun R => ?_
  dsimp only [Function.comp_apply]
  rw [mul_right_comm, neg_mul, Real.exp_neg, two_mul, Real.exp_add, ← sq, ← inv_pow,
    Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity), div_eq_mul_inv]

theorem mass_decay (D : ℝ) :
    Tendsto (fun R : ℕ => exp R ^ 2 * (D * exp (-π * R))) atTop (𝓝 0) := by
  have hπ : 0 < π - 2 := sub_pos.mpr (by linarith [Real.pi_gt_three])
  have he := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (π - 2) hπ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul D
  rw [mul_zero] at he
  refine he.congr fun R => ?_
  dsimp only [Function.comp_apply]
  rw [rpow_zero, one_mul, mul_left_comm (exp _ ^ 2), ← Real.exp_natCast_mul, ← Real.exp_add]
  push_cast
  ring_nf

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation
end
