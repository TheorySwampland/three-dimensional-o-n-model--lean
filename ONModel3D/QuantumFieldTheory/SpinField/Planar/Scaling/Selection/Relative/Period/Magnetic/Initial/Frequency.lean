module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Channel
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real and imaginary Fourier modes may be read in the presence
of any fixed square-integrable exterior observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open Critical MeasureTheory Filter
open Stress.Shear.Net.Law (memLp_exp)
open scoped Topology

def wave (a : ℂ) (t : ℝ) := (a * Complex.exp (Complex.I * (t:ℂ))).re

def phase (a : ℂ) (k : ℕ) := (a * Complex.I^k).re

theorem phase_le {a : ℂ} (ha : ‖a‖ ≤ 1) (k : ℕ) : |phase a k| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rwa [norm_mul,norm_pow,Complex.norm_I,one_pow,mul_one]

theorem wave_le (a : ℂ) (t : ℝ) : |wave a t| ≤ ‖a‖ := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,mul_one]

theorem wave_series (a : ℂ) (t : ℝ) :
    HasSum (fun k : ℕ => phase a k / k.factorial * t^k) (wave a t) := by
  have h := Complex.reCLM.hasSum
    ((NormedSpace.expSeries_div_hasSum_exp (Complex.I * (t:ℂ))).mul_left a)
  rw [wave,Complex.exp_eq_exp_ℂ]
  refine h.congr_fun fun k => ?_
  have he : a * ((Complex.I * (t:ℂ))^k / k.factorial) =
      (a * Complex.I^k) * ((t^k / k.factorial : ℝ) : ℂ) := by
    rw [mul_pow,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
    ring
  rw [he,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  unfold phase
  ring

variable {μ : FieldLaw 2} {Z : Field 2 → ℝ} {f : SpinTest 2}

theorem wave_integrable (hZ : MemLp Z 2 μ.toMeasure) (a : ℂ) (f : SpinTest 2) :
    Integrable (fun ω => wave a (ω f) * Z ω) μ.toMeasure := by
  have hm : Continuous (fun ω : Field 2 => wave a (ω f)) := by
    unfold wave
    fun_prop
  refine ((hZ.integrable (by norm_num)).norm.const_mul ‖a‖).mono'
    (hm.aestronglyMeasurable.mul hZ.aestronglyMeasurable) (.of_forall fun ω => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).trans_le (wave_le a _)) (norm_nonneg _)

theorem wave_moment (hm : FirstZero.RegularLaw μ) (hZ : MemLp Z 2 μ.toMeasure)
    (hf : HasCompactSupport ⇑f) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    HasSum (fun k : ℕ => phase a k / k.factorial * ∫ ω, (ω f)^k * Z ω ∂μ.toMeasure)
      (∫ ω, wave a (ω f) * Z ω ∂μ.toMeasure) := by
  let b (k : ℕ) (ω : Field 2) := |ω f|^k / k.factorial * |Z ω|
  have hb (ω) : HasSum (fun k => b k ω) (Real.exp |ω f| * |Z ω|) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp |ω f|).mul_right _
  have hi : Integrable (fun ω => ∑' k, b k ω) μ.toMeasure := by
    simp_rw [fun ω => (hb ω).tsum_eq]
    exact (memLp_exp hm hf).integrable_mul hZ.abs
  let F (k : ℕ) (ω : Field 2) := phase a k / k.factorial * (ω f)^k * Z ω
  have hu (k) : AEStronglyMeasurable (F k) μ.toMeasure :=
    (aestronglyMeasurable_const.mul ((continuous_eval_const f).pow k).aestronglyMeasurable).mul
      hZ.aestronglyMeasurable
  have hs : HasSum (fun k => ∫ ω, F k ω ∂μ.toMeasure)
      (∫ ω, wave a (ω f) * Z ω ∂μ.toMeasure) := by
    refine hasSum_integral_of_dominated_convergence b hu (fun k => .of_forall fun ω => ?_)
      (.of_forall fun ω => (hb ω).summable) hi
      (.of_forall fun ω => (wave_series a (ω f)).mul_right _)
    simp only [F,b,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,Nat.abs_cast]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (phase_le ha k) (Nat.cast_nonneg _)) (by positivity)).trans_eq ?_
    ring
  refine hs.congr_fun fun k => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ω => (mul_assoc _ _ _).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
