module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Symbol
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Fourier inversion for the absolutely summable spin and current kernels at positive field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole

open MeasureTheory Stiffness
open scoped ComplexConjugate

variable {K : Site → ℝ}

/-- The lattice Fourier series, with the convention of the twist symbol. -/
def transform (K : Site → ℝ) (k : Momentum) : ℂ :=
  ∑' x, (K x : ℂ) * Twist.wave k x

theorem summable_wave (hK : Summable K) (k : Momentum) :
    Summable fun x => (K x : ℂ) * Twist.wave k x := by
  refine Summable.of_norm_bounded hK.norm fun x => ?_
  rw [norm_mul,Twist.norm_wave,mul_one,Complex.norm_real]

theorem continuous_transform (hK : Summable K) : Continuous (transform K) := by
  refine continuous_tsum (fun x => continuous_const.mul (Twist.continuous_wave x))
    hK.norm fun x k => ?_
  rw [norm_mul,Twist.norm_wave,mul_one,Complex.norm_real]

theorem transform_re (hK : Summable K) (k : Momentum) :
    (transform K k).re = ∑' x, K x * Real.cos (∑ l, k l * (x l : ℝ)) := by
  rw [transform, Complex.re_tsum (summable_wave hK k)]
  refine tsum_congr fun x => ?_
  rw [Complex.re_ofReal_mul,Twist.wave_eq,mul_comm Complex.I,
    Complex.exp_ofReal_mul_I_re,Real.cos_neg]

theorem transform_zero (hK : Summable K) : (transform K 0).re = ∑' x, K x := by
  simp [transform_re hK]

theorem symbol (hK : Summable K) : HasSymbol K 0 (transform K) := by
  have hc := continuous_transform hK
  refine ⟨hc.continuousOn.integrableOn_compact Twist.isCompact_zone,hc.continuousOn,fun x => ?_⟩
  let F (y : Site) (k : Momentum) := (K y : ℂ) * Twist.wave k (y - x)
  have hi (y : Site) : IntegrableOn (F y) zone :=
    (continuous_const.mul (Twist.continuous_wave _)).continuousOn.integrableOn_compact
      Twist.isCompact_zone
  have hs : Summable fun y => ∫ k in zone, ‖F y k‖ := by
    simp only [F,norm_mul,Twist.norm_wave,mul_one,Complex.norm_real,setIntegral_const,smul_eq_mul]
    exact hK.norm.mul_left _
  have he (k : Momentum) :
      Complex.exp (Complex.I * (∑ i, k i * ((x i : ℝ) + (0 : Momentum) i) : ℝ)) *
        transform K k = ∑' y, F y k := by
    simp only [Pi.zero_apply,add_zero]
    have hw : Complex.exp (Complex.I * (∑ i, k i * (x i : ℝ) : ℝ)) = Twist.wave k (-x) := by
      simp [Twist.wave]
    rw [hw,transform,← tsum_mul_left]
    refine tsum_congr fun y => ?_
    unfold F
    rw [sub_eq_add_neg,Twist.wave_add]
    ring
  simp only [he]
  rw [← (hasSum_integral_of_summable_integral_norm hi hs).tsum_eq]
  simp only [F,integral_const_mul,Twist.integral_wave,sub_eq_zero]
  rw [tsum_eq_single x (fun y hy => by simp [hy]),ite_eq_left rfl,mul_div_cancel_right₀]
  exact pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole
end
