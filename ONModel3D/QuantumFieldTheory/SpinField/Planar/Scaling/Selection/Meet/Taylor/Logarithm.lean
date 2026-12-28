module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Quotient
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity

/-! Both real updates come from the same exponential tilt. Integrate
the posterior of the log likelihood coefficient by coefficient, and
compare to the actual logarithm by the real mean value theorem. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor

open UniqueCFT.Report Finset PowerSeries

variable {Ω : Type*} [Fintype Ω] (q : Law Ω) (L : Ω → ℝ)

def logarithm : PowerSeries ℝ := PowerSeries.mk fun i =>
  match i with
  | 0 => 0
  | j+1 => coeff j (response q L L) / (j+1:ℝ)

theorem log_zero : coeff 0 (logarithm q L) = 0 := by rw [logarithm,coeff_mk]

theorem log_coeff (i : ℕ) : coeff (i+1) (logarithm q L) =
    coeff i (response q L L) / (i+1:ℝ) := by rw [logarithm,coeff_mk]

theorem log_one : coeff 1 (logarithm q L) = q.mean L := by
  rw [log_coeff q L 0,zero,Nat.cast_zero,zero_add,div_one]

theorem log_value (n : ℕ) (t : ℝ) :
    value t (n+1) (logarithm q L) =
      ∑ i ∈ range (n+1), t^(i+1) * (coeff i (response q L L) / (i+1:ℝ)) := by
  rw [value,WordJet.read,sum_range_succ']
  simp only [coeff_rescale,log_coeff,log_zero,mul_zero,add_zero]

theorem log_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => value s (n+1) (logarithm q L))
      (value t n (response q L L)) t := by
  simp_rw [log_value]
  rw [value,WordJet.read]
  refine HasDerivAt.fun_sum fun i _ => ?_
  rw [coeff_rescale]
  have he := (hasDerivAt_pow (i+1) t).mul_const (coeff i (response q L L) / (i+1:ℝ))
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_right_comm,
    mul_div_cancel₀ _ (by positivity : (i+1:ℝ) ≠ 0),mul_comm] at he
  exact he

theorem actual_deriv (t : ℝ) : HasDerivAt (fun s => Real.log (normal q L s))
    (actual q L L t) t := by
  apply HasDerivAt.log _ (normal_pos q L t).ne'
  unfold normal numerator Law.mean
  refine HasDerivAt.fun_sum fun x _ => HasDerivAt.const_mul _ ?_
  simpa [mul_comm] using ((hasDerivAt_id' t).mul_const (L x)).exp

theorem error_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => Real.log (normal q L s) - value s (n+1) (logarithm q L))
      (actual q L L t - value t n (response q L L)) t :=
  (actual_deriv q L t).sub (log_deriv q L n t)

theorem mean_value (n : ℕ) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, Real.log (normal q L 1) - WordJet.read (n+1) (logarithm q L) =
      actual q L L t - value t n (response q L L) := by
  let f := fun t => Real.log (normal q L t) - value t (n+1) (logarithm q L)
  let g := fun t => actual q L L t - value t n (response q L L)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (continuous_iff_continuousAt.mpr fun x => (error_deriv q L n x).continuousAt).continuousOn
    (fun x _ => error_deriv q L n x)
  have hz : f 0 = 0 := by
    have hu : normal q L 0 = 1 := by simp only [normal,zero_mul,Real.exp_zero,Law.mean_const]
    simp only [f,hu,Real.log_one,log_value,zero_pow (Nat.succ_ne_zero _),zero_mul,
      sum_const_zero,sub_zero]
  rw [hz,sub_zero,sub_zero,div_one] at he
  refine ⟨t,Set.Ioo_subset_Icc_self ht,(he.trans ?_).symm⟩
  unfold f value
  rw [rescale_one]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor
