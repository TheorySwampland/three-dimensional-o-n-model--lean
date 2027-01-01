module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Substitute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Logarithm
import Mathlib.Tactic.FieldSimp

/-! The scalar Bayesian partition is the exponential of the Taylor logarithm and is the average of the individual formal tilts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade

open Finset PowerSeries WordJet
open scoped Classical

variable {n i j : ℕ} {x y : Pair}

open UniqueCFT.Report (Law)
open Meet.Taylor (partition logarithm response series partition_unit series_coeff
  log_zero log_coeff)

variable {Ω : Type} [Fintype Ω] (p : Law Ω)

theorem tilt_log {f : Direction} (hf : constantCoeff f = 1) :
    Shield.tilt (logOf f) = f := by
  have h : HasSubst (f - 1) := .of_constantCoeff_zero' (by rw [map_sub,hf,map_one,sub_self])
  rw [Shield.tilt,logOf_eq,← subst_comp_subst_apply HasSubst.log h,subst_exp_log,
    subst_add h,subst_X h,← coe_substAlgHom h,map_one,add_sub_cancel]

theorem log_tilt {f : Direction} (hf : constantCoeff f = 0) :
    logOf (Shield.tilt f) = f := by
  have h := HasSubst.of_constantCoeff_zero' hf
  have he := subst_comp_subst_apply (show HasSubst (PowerSeries.exp ℝ - 1) from HasSubst.exp_sub_one) h (PowerSeries.log ℝ)
  rw [subst_log_exp_sub_one,subst_X h,← coe_substAlgHom h,map_sub,map_one,coe_substAlgHom h] at he
  rw [Shield.tilt,logOf_eq]
  exact he.symm

def mean (f : Ω → Direction) := ∑ x, p.mass x • f x

theorem constant_mean {f : Ω → Direction} (hf : ∀ x, constantCoeff (f x) = 1) :
    constantCoeff (mean p f) = 1 := by
  simp only [mean,map_sum,smul_eq_C_mul,map_mul,constantCoeff_C,hf,mul_one]
  simpa only [Law.mean,mul_one] using p.mean_const 1

theorem partition_ray (L : Ω → ℝ) :
    mean p (fun x => Shield.tilt (ray (L x))) = partition p L := by
  ext k
  rw [mean,map_sum,partition,series_coeff,Law.mean]
  refine sum_congr rfl fun x _ => ?_
  rw [map_smul,smul_eq_mul,Shield.tilt,ray,← smul_eq_C_mul,← rescale_eq_subst,
    coeff_rescale,coeff_exp,Pi.one_apply,one_mul]
  simp [div_eq_mul_inv]

theorem partition_derivative (L : Ω → ℝ) :
    derivative (partition p L) = series p L L := by
  ext n
  rw [coeff_derivative,partition,series_coeff,series_coeff,mul_comm _ (n+1:ℝ),← Law.mean_const_mul]
  refine congrArg p.mean (funext fun x => ?_)
  rw [Pi.one_apply,one_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ']
  field_simp

theorem log_partition (L : Ω → ℝ) : logOf (partition p L) = logarithm p L := by
  have hc : constantCoeff (logarithm p L) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,log_zero]
  have hd : derivative (logarithm p L) = response p L L := by
    ext i
    rw [coeff_derivative,log_coeff,div_mul_cancel₀ _ (by positivity : (i+1:ℝ) ≠ 0)]
  have he : Shield.tilt (logarithm p L) = partition p L := by
    refine Shield.tilt_unique hc (by rw [← coeff_zero_eq_constantCoeff_apply,partition_unit]) ?_
    rw [partition_derivative,hd,mul_comm,Meet.Taylor.multiply]
  rw [← he,log_tilt hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade
end
