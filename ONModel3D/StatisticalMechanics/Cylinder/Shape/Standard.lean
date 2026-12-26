module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Span
public import ONModel3D.StatisticalMechanics.Cylinder.Excess.Scale
import Mathlib.Tactic

/-! The integration window at positive power distance from the inverse-square field scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor total)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]
variable {a b : ℕ+ → ℝ}
open Excess (upper lower)
variable {δ : ℝ}

theorem Span.standard (hδ : 0 < δ) (hd : δ < 1) : Span (lower δ) (upper δ) where
  small := tendsto_nhdsWithin_iff.mpr
    ⟨Excess.lower_small hδ, .of_forall fun L => Excess.lower_pos _ L⟩
  large := by
    refine ((tendsto_rpow_atTop (sub_pos.mpr hd)).comp Skew.width_limit).congr fun L => ?_
    rw [Function.comp_apply, Real.rpow_sub (width_pos L), Real.rpow_one,
      Excess.lower_eq, div_eq_mul_inv, upper]
  far := Excess.upper_far hδ
  product := .of_forall fun L => by
    rw [Excess.lower_eq, inv_mul_cancel₀ (Excess.upper_pos δ L).ne']

theorem upper_twice (δ : ℝ) (L : ℕ+) : upper δ (2*L) = 2^δ * upper δ L := by
  rw [upper, upper, Excess.twice_val, Real.mul_rpow (by norm_num) (width_pos L).le]

theorem upper_twice_le (hd : δ ≤ 1) (L : ℕ+) : upper δ (2*L) ≤ 2 * upper δ L := by
  rw [upper_twice]
  refine mul_le_mul_of_nonneg_right ?_ (Excess.upper_pos _ _).le
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hd).trans_eq (Real.rpow_one _)

theorem width_weight (δ : ℝ) (L : ℕ+) :
    (L.val : ℝ) * lower δ L = (L.val : ℝ) ^ (1 - δ) := by
  rw [Real.rpow_sub (width_pos L), Real.rpow_one, Excess.lower_eq, upper, div_eq_mul_inv]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
