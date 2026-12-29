module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two half-line transforms and Fourier inversion fix all normalization constants. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped FourierTransform Real

variable {b : ℝ}

theorem integrable_kernel (hb : 0 < b) : Integrable (kernel b) := by
  have h := (integrable_inv_one_add_mul_sq (b := b⁻¹) (by positivity)).const_mul
    (1 / (Real.pi*b))
  refine h.congr (.of_forall fun x => ?_)
  change 1 / (Real.pi*b) * (1 + (b⁻¹*x)^2)⁻¹ = b / (Real.pi*(b^2+x^2))
  have hs : 0 < b^2+x^2 := by positivity
  field_simp

private noncomputable def wave (b x : ℝ) : ℂ :=
  Complex.exp ((-2 * (π:ℂ) * b) * (|x|:ℝ))

private theorem integrable_wave (hb : 0 < b) : Integrable (wave b) := by
  let a : ℂ := -2 * π * b
  have ha : a.re < 0 := by
    have : a.re = -(2*π*b) := by simp [a]
    rw [this]
    exact neg_neg_of_pos (by positivity)
  have hp : IntegrableOn (wave b) (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_complex_Ioi ha 0).congr <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simp only [wave,a,abs_of_pos (mem_Ioi.mp hx)]
  have hm : IntegrableOn (wave b) (Iic (0:ℝ)) :=
    (integrableOn_exp_mul_complex_Iic (a := -a) (by simpa using ha) 0).congr <| by
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      simp only [wave,a,abs_of_nonpos (mem_Iic.mp hx),Complex.ofReal_neg,mul_neg,neg_mul]
  exact (integrableOn_univ.mp (by simpa using hp.union hm))

private theorem wave_fourier (hb : 0 < b) : 𝓕 (wave b) = fun y => (kernel b y : ℂ) := by
  funext y
  let a : ℂ := -2 * π * b
  let t : ℂ := -2 * π * y * Complex.I
  have hp : (t+a).re < 0 := by simp [t,a,mul_assoc, Real.pi_pos, hb]
  have hm : 0 < (t-a).re := by simp [t,a,mul_assoc, Real.pi_pos, hb]
  let F (x : ℝ) := Complex.exp ((-2 * π * x * y:ℝ) * Complex.I) * wave b x
  have he (x : ℝ) : F x = Complex.exp (t * x + a * (|x|:ℝ)) := by
    unfold F wave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    unfold a t
    ring
  have hu (x : ℝ) (hx : 0 < x) : F x = Complex.exp ((t+a) * x) := by
    rw [he,abs_of_pos hx,add_mul]
  have hv (x : ℝ) (hx : x ≤ 0) : F x = Complex.exp ((t-a) * x) := by
    rw [he,abs_of_nonpos hx,Complex.ofReal_neg,mul_neg,sub_mul,sub_eq_add_neg]
  have hi : Integrable F := by
    apply Integrable.mono' (integrable_wave hb).norm (by unfold F wave; fun_prop)
    exact .of_forall fun x => by simp [F,Complex.norm_exp]
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  change (∫ x, F x) = _
  rw [← integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi hi,compl_Ioi,
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => hu x hx),
    setIntegral_congr_fun measurableSet_Iic (fun x hx => hv x hx),
    integral_exp_mul_complex_Ioi hp,integral_exp_mul_complex_Iic hm]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,kernel]
  have hu' : t+a ≠ 0 := fun h => by simp [h] at hp
  have hv' : t-a ≠ 0 := fun h => by simp [h] at hm
  have hq : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hb' : (b:ℂ)^2+(y:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show 0 < b^2+y^2 by positivity).ne'
  push_cast
  field_simp
  unfold t a
  ring_nf
  simp [Complex.I_sq]

theorem transform_kernel (hb : 0 < b) (y : ℝ) :
    transform (kernel b) y = (Real.exp (-b * |y|) : ℂ) := by
  have hi : Integrable (𝓕 (wave b)) := by
    rw [wave_fourier hb]
    exact (integrable_kernel hb).ofReal
  have h := (integrable_wave hb).fourierInv_fourier_eq hi
    (v := y / (2*π)) (by unfold wave; fun_prop)
  rw [wave_fourier hb, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
  refine Eq.trans ?_ (h.trans ?_)
  · unfold transform
    apply integral_congr_ae
    filter_upwards with x
    rw [smul_eq_mul,mul_comm]
    congr 2
    push_cast
    have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  · rw [wave,Complex.ofReal_exp,abs_div,abs_of_pos (by positivity : 0 < 2*π)]
    congr 1
    push_cast
    have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
