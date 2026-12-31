module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Wall
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Definition
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Norm conventions for the local transfer. The finite free reference
of the order-p wall prediction at radius n has radius 4n. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse

open MeasureTheory Direction
open Synchronous (Reading)
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
open Heated.Rigid.Truncate (high)
open scoped ENNReal

variable (ν : Law) (X : Reading) {k : ℕ}

theorem moment_eq (hk : 0 < k) :
    moment ν k X = (∫ σ, |X σ|^k ∂ν.toMeasure)^((k:ℝ)⁻¹) := by
  rw [moment,toReal_eLpNorm,lpNorm_eq_integral_norm_rpow_toReal (by positivity)
    (ENNReal.natCast_ne_top k) X.continuous.aestronglyMeasurable,ENNReal.toReal_natCast]
  simp only [Real.norm_eq_abs,Real.rpow_natCast]

theorem moment_pow (hk : 0 < k) :
    moment ν k X ^ k = ∫ σ, |X σ|^k ∂ν.toMeasure := by
  rw [moment_eq ν X hk]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) hk.ne'

theorem moment_mono {a b : ℝ≥0∞} (h : a ≤ b) : moment ν a X ≤ moment ν b X := by
  have hi : MemLp X b ν.toMeasure :=
    X.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  exact ENNReal.toReal_mono hi.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le h)

theorem moment_div (p : ℝ≥0∞) {w : ℝ} (hw : 0 ≤ w) :
    moment ν p (w⁻¹ • X) = moment ν p X / w := by
  change lpNorm (w⁻¹ • (X : SpinConfiguration 2 → ℝ)) p ν.toMeasure = lpNorm X p ν.toMeasure / w
  rw [lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hw),inv_mul_eq_div]

theorem high_eq (β : ℝ) (n : ℕ) (X : Reading) {k : ℕ} (hk : 0 < k) :
    high β k X n = moment (Detect.freeCube β n) k (Determinant.predict β (box (n-1)) X) := by
  rw [moment_eq _ _ hk]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse
end
