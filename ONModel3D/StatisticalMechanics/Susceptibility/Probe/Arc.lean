module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Velocity

/-! Pointwise semicircles in the upper half-plane. At time one the endpoint
has coordinates `(p*q,q)`; the speed times the parameter equals the height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe.Arc

def amplitude (p q t : ℝ) := q * (1+p^2)/(1+t^2*p^2)

def horizontal (p q t : ℝ) := t^2 * (p * amplitude p q t)

def vertical (p q t : ℝ) := t * amplitude p q t

def tangent (p q t : ℝ) := 2*t*p * (q*(1+p^2)) / (1+t^2*p^2)^2

def normal (p q t : ℝ) := (1-t^2*p^2) * (q*(1+p^2)) / (1+t^2*p^2)^2

theorem den_pos (p t : ℝ) : 0 < 1+t^2*p^2 := by positivity

theorem amplitude_pos (p : ℝ) {q : ℝ} (hq : 0 < q) (t : ℝ) : 0 < amplitude p q t := by
  unfold amplitude; positivity

theorem amplitude_zero (p q : ℝ) : amplitude p q 0 = q * (1+p^2) := by simp [amplitude]

theorem amplitude_one (p q : ℝ) : amplitude p q 1 = q := by
  simp only [amplitude, one_pow, one_mul]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem horizontal_one (p q : ℝ) : horizontal p q 1 = p*q := by simp [horizontal, amplitude_one]

theorem vertical_one (p q : ℝ) : vertical p q 1 = q := by simp [vertical, amplitude_one]

theorem continuous_amplitude (p q : ℝ) : Continuous (amplitude p q) := by
  unfold amplitude
  exact continuous_const.div (by fun_prop) (fun t => (den_pos p t).ne')

theorem continuous_tangent (p q : ℝ) : Continuous (tangent p q) := by
  unfold tangent
  exact Continuous.div (by fun_prop) (by fun_prop) (fun t => (sq_pos_of_pos (den_pos p t)).ne')

theorem continuous_normal (p q : ℝ) : Continuous (normal p q) := by
  unfold normal
  exact Continuous.div (by fun_prop) (by fun_prop) (fun t => (sq_pos_of_pos (den_pos p t)).ne')

theorem deriv_amplitude (p q t : ℝ) : HasDerivAt (amplitude p q)
    (-(q*(1+p^2))*(2*t*p^2)/(1+t^2*p^2)^2) t := by
  refine ((hasDerivAt_const t (q*(1+p^2))).fun_div
    ((((hasDerivAt_id' t).fun_pow 2).mul_const (p^2)).const_add 1) (den_pos p t).ne').congr_deriv ?_
  ring

theorem deriv_horizontal (p q t : ℝ) : HasDerivAt (horizontal p q) (tangent p q t) t := by
  refine (((hasDerivAt_id' t).fun_pow 2).fun_mul ((deriv_amplitude p q t).const_mul p)).congr_deriv ?_
  unfold tangent amplitude
  have := den_pos p t
  field_simp
  ring

theorem deriv_vertical (p q t : ℝ) : HasDerivAt (vertical p q) (normal p q t) t := by
  refine ((hasDerivAt_id' t).fun_mul (deriv_amplitude p q t)).congr_deriv ?_
  unfold normal amplitude
  have := den_pos p t
  field_simp
  ring

theorem speed (p q t : ℝ) :
    (t * tangent p q t)^2 + (t * normal p q t)^2 = vertical p q t ^ 2 := by
  unfold tangent normal vertical amplitude
  have := den_pos p t
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe.Arc
end
