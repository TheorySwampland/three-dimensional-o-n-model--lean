module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Weight
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Envelope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A change of variables realizes logarithmic derivatives on the spatial density. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open Real
open scoped Topology

variable {b : ℝ}

namespace Tail

variable {f : ℕ → ℝ → ℝ}

private noncomputable def atScale (g : ℝ → ℝ) (s x : ℝ) : ℂ :=
  Complex.ofReal (exp (-s) * g (exp (-s) * x)) * Complex.exp (Complex.I * (x:ℂ))

private theorem integral_scale (g : ℝ → ℝ) (s : ℝ) :
    transform g (exp s) = ∫ x, atScale g s x := by
  let u := exp (-s)
  let F (x : ℝ) := (g x:ℂ) * Complex.exp (Complex.I * (exp s:ℂ) * (x:ℂ))
  have hu : 0 < u := exp_pos _
  have hh (x : ℝ) : atScale g s x = u • F (u*x) := by
    change Complex.ofReal (u * g (u*x)) * _ = _
    rw [Complex.ofReal_mul,mul_assoc,Complex.real_smul]
    unfold F
    have he : exp s * u = 1 := by unfold u; rw [exp_neg,mul_inv_cancel₀ (exp_pos _).ne']
    rw [Complex.ofReal_mul,← mul_assoc (Complex.I * _),mul_assoc Complex.I _ (u:ℂ),
      ← Complex.ofReal_mul,he,Complex.ofReal_one,mul_one]
  simp_rw [hh]
  rw [integral_smul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hu),
    smul_smul,mul_inv_cancel₀ hu.ne',one_smul]
  rfl

private theorem has_scale (h : Tail f) (n : ℕ) (x s : ℝ) :
    HasDerivAt (fun t => atScale (f n) t x) (atScale (euler (f n)) s x) s := by
  have hu : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-s)) s := by
    simpa using (hasDerivAt_id' s).neg.exp
  have hv := ((h.smooth n).differentiable (by simp) (exp (-s)*x)).hasDerivAt.comp s
    (hu.mul_const x)
  refine ((hu.fun_mul hv).ofReal_comp.mul_const (Complex.exp (Complex.I * (x:ℂ)))).congr_deriv ?_
  unfold atScale euler
  simp only [Function.comp_apply]
  congr 2
  ring

private theorem majorant (h : Tail f) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, ‖atScale (f n) t x‖ ≤
      C * (exp (-t) + exp t) * (1+x^2)⁻¹ := by
  obtain ⟨C,hc,hb⟩ := h.envelope
  refine ⟨C,hc,fun t x => ?_⟩
  rw [atScale,norm_mul,Complex.norm_real,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.I_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,exp_zero,mul_one]
  rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (hb n _) (exp_pos _).le).trans ?_
  rw [exp_neg]
  rw [← div_eq_mul_inv,← div_eq_mul_inv,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  nlinarith only [show 0 ≤ C * (exp t)^2 by positivity,show 0 ≤ C*x^2 by positivity]

private theorem scale_measurable (h : Tail f) (n : ℕ) (s : ℝ) :
    AEStronglyMeasurable (atScale (f n) s) volume := by
  have hm := (h.smooth n).continuous
  apply Continuous.aestronglyMeasurable
  unfold atScale
  fun_prop

private theorem scale_deriv (h : Tail f) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun t => transform (f n) (exp t))
      (transform (euler (f n)) (exp s)) s := by
  let G t := exp (-t) + exp t
  obtain ⟨C,hC,hc⟩ := h.shift.majorant n
  obtain ⟨D,_,hd⟩ := h.majorant n
  have hg : Continuous G := by unfold G; fun_prop
  have hn := hg.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_one (G s)))
  simp_rw [integral_scale]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := atScale (f n)) (F' := atScale (euler (f n))) hn
    (.of_forall (h.scale_measurable n))
    ((integrable_inv_one_add_sq.const_mul (D * G s)).mono' (h.scale_measurable n s)
      (.of_forall (hd s)))
    (h.shift.scale_measurable n s) ?_ (integrable_inv_one_add_sq.const_mul (C * (G s+1)))
      (.of_forall fun x t _ => h.has_scale n x t)).2
  refine ae_of_all _ fun x t ht => (hc t x).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show G t < G s+1 from ht).le hC) (by positivity)

theorem logarithmic (h : Tail f) (j n : ℕ) :
    iteratedDeriv j (fun s => transform (f n) (exp s)) =
      fun s => transform (euler^[j] (f n)) (exp s) := by
  induction j with
  | zero => exact iteratedDeriv_zero
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext s
    rw [Function.iterate_succ_apply']
    exact ((h.rotate j).scale_deriv n s).deriv

end Tail

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
