module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Pair.Diagram
import Mathlib.Tactic.Linarith

/-! The relative refinement of the two legs is bounded by the
sum of the absolute clock offsets. Its cost is linear in the
common window, including the normalization by the outer clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis

open Network Network.Flow Real
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {u v : ℤ} {A : ℝ}

def length (F : Frame κ) (N : Tuning κ) := (N.apart + 3:ℝ) * log F.period

theorem unit_le (F : Frame κ) (N : Tuning κ) (u v : ℤ) :
    (unit F N u v).val ≤ 1 :=
  (mul_le_of_le_one_right (F.finer N.apart).property.le (F.finer_le _)).trans (F.finer_le _)

theorem width (hu : |(u:ℝ)| ≤ A) (hv : |(v:ℝ)| ≤ A) :
    ((u-v).toNat:ℝ) ≤ 2*A := by
  have h : ((u-v).toNat:ℝ) ≤ |((u-v:ℤ):ℝ)| := by
    exact_mod_cast (show ((u-v).toNat:ℤ) ≤ |u-v| by
      have := le_abs_self (u-v)
      have := abs_nonneg (u-v)
      omega)
  rw [Int.cast_sub] at h
  exact h.trans (((abs_sub ..).trans (add_le_add hu hv)).trans_eq (two_mul A).symm)

theorem log_unit (F : Frame κ) (N : Tuning κ) (u v : ℤ) :
    log (unit F N u v).val = -((N.apart:ℝ) + (u-v).toNat) * log F.period := by
  change log ((F.period^N.apart)⁻¹ * (F.period^(u-v).toNat)⁻¹) = _
  rw [log_mul (inv_pos.mpr (pow_pos F.period_pos _)).ne'
    (inv_pos.mpr (pow_pos F.period_pos _)).ne',log_inv,log_inv,log_pow,log_pow]
  ring

theorem heights (F : Frame κ) (N : Tuning κ) (hA : 1 ≤ A)
    (hu : |(u:ℝ)| ≤ A) (hv : |(v:ℝ)| ≤ A) :
    log (unit F N u v).val⁻¹ ≤ length F N * A ∧
      |log (F.period^u * (unit F N u v).val)| ≤ length F N * A := by
  have h := log_nonneg F.period_gt.le
  have hm := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) N.apart) hA
  have h₀ : (0:ℝ) ≤ N.apart + ((u-v).toNat:ℝ) := by positivity
  have h₁ : (N.apart:ℝ)+(u-v).toNat+A ≤ (N.apart+3:ℝ)*A := by
    linarith only [width hu hv,hm]
  rw [log_inv,log_mul (zpow_pos F.period_pos _).ne' (unit F N u v).property.ne',
    log_zpow,log_unit,neg_mul,neg_neg,abs_le,length,mul_right_comm]
  have ht := mul_le_mul_of_nonneg_right h₁ h
  have hl := mul_le_mul_of_nonneg_right (abs_le.mp hu).1 h
  have hr := mul_le_mul_of_nonneg_right (abs_le.mp hu).2 h
  have hp := mul_nonneg (zero_le_one.trans hA) h
  have hn := mul_nonneg h₀ h
  constructor
  · linarith only [ht,hp]
  constructor <;> linarith only [ht,hl,hr,hp,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis
end
