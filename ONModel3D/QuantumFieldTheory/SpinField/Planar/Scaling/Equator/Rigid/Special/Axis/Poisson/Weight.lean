module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Envelope
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! High frequency moments are controlled by the ordinary derivatives of each tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson

open MeasureTheory Set Filter
open scoped Real FourierTransform Topology

variable {b : ℝ}

namespace Tail

variable {f : ℕ → ℝ → ℝ}

theorem envelope (h : Tail f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n x, ‖f n x‖ ≤ C * (1 + x^2)⁻¹ := by
  obtain ⟨C,hc,hh⟩ := h.decay 0
  refine ⟨2*C,by positivity,fun n x => ?_⟩
  by_cases hx : ‖x‖ < n+1
  · rw [h.vanish _ _ hx,norm_zero]
    positivity
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have h₁ : 1 ≤ ‖x‖ := le_trans (by simp) (not_lt.mp hx)
  have hb : 1 ≤ x^2 := by simpa only [Real.norm_eq_abs,sq_abs] using one_le_pow₀ h₁ (n := 2)
  have hu : ‖f n x‖ * x^2 ≤ C := by
    simpa only [iteratedDeriv_zero,Real.norm_eq_abs,Nat.zero_add,sq_abs] using hh n x
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hb _) (norm_nonneg _)).trans
    (by linarith only [hu])

theorem integrable (h : Tail f) (n : ℕ) : Integrable (f n) := by
  obtain ⟨C,_,hc⟩ := h.envelope
  exact (integrable_inv_one_add_sq.const_mul C).mono'
    (h.smooth n).continuous.aestronglyMeasurable (.of_forall (hc n))

theorem mass_limit (h : Tail f) : Tendsto (fun n => ∫ x, ‖f n x‖) atTop (𝓝 0) := by
  obtain ⟨C,hc,hb⟩ := h.envelope
  have he (x : ℝ) : ∀ᶠ n : ℕ in atTop, ‖f n x‖ = (0:ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with n hn
    rw [h.vanish n x (hn.trans_lt (lt_add_one _)),norm_zero]
  have hl : Tendsto (fun n => ∫ x, ‖f n x‖) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (h.integrable n).norm.1)
      (integrable_inv_one_add_sq.const_mul C) (fun n => .of_forall fun x => ?_)
      (.of_forall fun x => tendsto_const_nhds.congr' (EventuallyEq.symm (he x)))
    exact (norm_norm _).le.trans (hb n x)
  simpa only [integral_zero] using hl

end Tail

theorem transform_eq (g : ℝ → ℝ) (y : ℝ) :
    transform g y = 𝓕 (fun x => (g x : ℂ)) (-(y/(2*π))) := by
  rw [Real.fourier_real_eq_integral_exp_smul,transform]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,mul_comm]
  congr 2
  push_cast
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

private theorem transform_step {f : ℝ → ℝ} (h : Differentiable ℝ f)
    (hi : Integrable f) (hd : Integrable (deriv f)) (y : ℝ) :
    ‖transform (deriv f) y‖ = ‖y‖ * ‖transform f y‖ := by
  let g (x : ℝ) : ℂ := f x
  have he : deriv g = fun x => Complex.ofReal (deriv f x) := by
    funext x
    exact (h x).hasDerivAt.ofReal_comp.deriv
  have hm : Differentiable ℝ g := fun x =>
    (h x).hasDerivAt.ofReal_comp.differentiableAt
  rw [transform_eq,← he,transform_eq,Real.fourier_deriv hi.ofReal hm (by rw [he]; exact hd.ofReal)]
  rw [norm_smul]
  congr 1
  simp only [norm_mul,Complex.norm_I,Complex.norm_real,norm_neg,norm_div,
    Real.norm_of_nonneg Real.pi_pos.le,Real.norm_ofNat,Complex.norm_ofNat]
  field_simp

namespace Tail

variable {f : ℕ → ℝ → ℝ}

private theorem iterate (h : Tail f) (k : ℕ) : Tail (fun n => iteratedDeriv k (f n)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    exact ih.next

private theorem frequency (h : Tail f) (k : ℕ) (n : ℕ) (y : ℝ) :
    ‖y‖^k * ‖transform (f n) y‖ = ‖transform (iteratedDeriv k (f n)) y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu := h.iterate k
    rw [pow_succ',mul_assoc,ih,iteratedDeriv_succ,
      transform_step ((hu.smooth n).differentiable (by simp))
        (hu.integrable n) (hu.next.integrable n)]

private theorem tends (h : Tail f) (k : ℕ) :
    Tendsto (fun n => ∫ x, ‖iteratedDeriv k (f n) x‖) atTop (𝓝 0) := by
  exact (h.iterate k).mass_limit

private theorem basic (g : ℝ → ℝ) (y : ℝ) :
    ‖transform g y‖ ≤ ∫ x, ‖g x‖ := by
  rw [transform_eq]
  simpa only [Complex.norm_real] using
    Real.norm_fourier_le_integral_norm (fun x => (g x:ℂ)) (-(y/(2*π)))

theorem bound (h : Tail f) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y : ℝ, 0 ≤ y → ‖transform (f n) y‖ ≤ ε / (1+y)^k := by
  have hp : 0 < ε / 2^k := by positivity
  filter_upwards [h.mass_limit.eventually_le_const hp,(h.tends k).eventually_le_const hp] with n hn hk
  intro y hy
  rw [le_div_iff₀ (by positivity),mul_comm]
  by_cases hx : y ≤ 1
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show 1+y ≤ 2 by linarith only [hx]) k) (norm_nonneg _)).trans ?_
    exact (le_div_iff₀' (by positivity)).mp ((basic _ _).trans hn)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show 1+y ≤ 2*y by linarith only [hx]) k) (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc,show y^k = ‖y‖^k by rw [Real.norm_of_nonneg hy],frequency h]
  exact (le_div_iff₀' (by positivity)).mp ((basic _ _).trans hk)

end Tail

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson
