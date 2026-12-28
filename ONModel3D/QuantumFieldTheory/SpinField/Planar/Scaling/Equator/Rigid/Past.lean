module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reading
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A positive mass density on logarithmic scales and its integral from
the infinite past. The constant c is the contact mass, in units of the
common coefficient of the density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Filter MeasureTheory Set
open scoped Topology

def total (c : ℝ) (F : ℝ → ℝ) (s : ℝ) := c + ∫ x in Iic s, Real.exp (F x)

def potential (c : ℝ) (F : ℝ → ℝ) (s : ℝ) := Real.log (total c F s)

/-- The logarithmic density is 3s + log N(s). These bounds allow both
signs of its derivative. -/
structure Density (F : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ F
  past : ∀ s, IntegrableOn (fun x => Real.exp (F x)) (Iic s)
  upper : ∀ s, deriv F s ≤ 2
  bounded : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, |deriv F x| ≤ A
  smooth : ∃ B : ℝ, 0 ≤ B ∧ ∀ x v, |deriv F (x + v) - deriv F x| ≤ B * |v|

variable {F : ℝ → ℝ} {c : ℝ}

namespace Density

theorem total_pos (h : Density F) (hc : 0 ≤ c) (s : ℝ) : 0 < total c F s := by
  have : NeZero (volume.restrict (Iic s)) := by
    simp [neZero_iff, Measure.restrict_eq_zero]
  exact add_pos_of_nonneg_of_pos hc (integral_exp_pos (h.past s))

theorem derivative (h : Density F) (c s : ℝ) :
    HasDerivAt (total c F) (Real.exp (F s)) s := by
  have he : total c F = fun t => total c F 0 + ∫ x in (0 : ℝ)..t, Real.exp (F x) := by
    funext t
    rw [← intervalIntegral.integral_Iic_sub_Iic (h.past 0) (h.past t)]
    unfold total
    ring
  have hf : Continuous (fun x => Real.exp (F x)) := h.diff.continuous.rexp
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).const_add _

theorem potential_deriv (h : Density F) (hc : 0 ≤ c) (s : ℝ) :
    HasDerivAt (potential c F) (Real.exp (F s) / total c F s) s :=
  (h.derivative c s).log (h.total_pos hc s).ne'

theorem slope_integrable (h : Density F) (s : ℝ) :
    IntegrableOn (fun x => Real.exp (F x) * deriv F x) (Iic s) := by
  obtain ⟨A, _, ha⟩ := h.bounded
  refine ((h.past s).mul_const A).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (h.diff.continuous.rexp.measurable.mul (measurable_deriv F)).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ha x) (Real.exp_pos _).le

theorem decay (h : Density F) :
    Tendsto (fun x => Real.exp (F x)) atBot (𝓝 0) :=
  tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
    (fun x _ => (h.diff x).hasDerivAt.exp) (h.slope_integrable 0) (h.past 0)

theorem slope (h : Density F) (s : ℝ) :
    (∫ x in Iic s, Real.exp (F x) * deriv F x) = Real.exp (F s) := by
  simpa using integral_Iic_of_hasDerivAt_of_tendsto'
    (fun x _ => (h.diff x).hasDerivAt.exp) (h.slope_integrable s) h.decay

theorem potential_range (h : Density F) (hc : 0 ≤ c) (s : ℝ) :
    deriv (potential c F) s ∈ Ioc (0 : ℝ) 2 := by
  have hp := h.total_pos hc s
  rw [(h.potential_deriv hc s).deriv]
  refine ⟨div_pos (Real.exp_pos _) hp, (div_le_iff₀ hp).mpr ?_⟩
  have he := integral_mono (h.slope_integrable s) ((h.past s).mul_const 2)
    (fun x => mul_le_mul_of_nonneg_left (h.upper x) (Real.exp_pos _).le)
  rw [h.slope, integral_mul_const] at he
  unfold total
  linarith

theorem acceleration (h : Density F) (hc : 0 ≤ c) (s : ℝ) :
    HasDerivAt (deriv (potential c F))
      (deriv (potential c F) s * (deriv F s - deriv (potential c F) s)) s := by
  have he : deriv (potential c F) = fun t => Real.exp (F t) / total c F t :=
    funext fun t => (h.potential_deriv hc t).deriv
  have hp := h.total_pos hc s
  rw [he]
  convert! (h.diff s).hasDerivAt.exp.div (h.derivative c s) hp.ne' using 1
  field_simp

theorem regular (h : Density F) (hc : 0 ≤ c) : Regular (potential c F) := by
  refine ⟨fun s => (h.potential_deriv hc s).differentiableAt,
    fun s => Ioc_subset_Icc_self (h.potential_range hc s), ?_⟩
  obtain ⟨A, hA, ha⟩ := h.bounded
  let d := deriv (potential c F)
  have hb (x : ℝ) : ‖d x * (deriv F x - d x)‖ ≤ 2 * (A + 2) := by
    have hd := h.potential_range hc x
    have hd' : ‖d x‖ ≤ 2 := (Real.norm_of_nonneg hd.1.le).trans_le hd.2
    rw [norm_mul]
    exact mul_le_mul hd' ((norm_sub_le _ _).trans
      (add_le_add ((Real.norm_eq_abs _).trans_le (ha x)) hd')) (norm_nonneg _) (by norm_num)
  refine ⟨2 * (A + 2), by positivity, fun s v => ?_⟩
  have hm := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (h.acceleration hc x).hasDerivWithinAt) (fun x _ => hb x)
    (mem_univ s) (mem_univ (s + v))
  simpa only [Real.norm_eq_abs, add_sub_cancel_left] using hm

end Density

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
