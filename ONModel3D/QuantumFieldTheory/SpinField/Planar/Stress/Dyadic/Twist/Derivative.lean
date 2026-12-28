module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Coordinate
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From curvature at zero to an orthogonal pin

The coordinate `1 - cos θ` has second derivative one at the origin.
Thus the initial slope of the logarithmic cost is precisely the angular
curvature, and the finite-increment bound passes to the derivative.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open Filter Function MeromorphicOn Metric Real Set
open scoped ComplexConjugate Topology

variable {f L : ℂ → ℂ} {K : ℝ}

private theorem second_angle (hf : AnalyticOnNhd ℂ f Set.univ)
    (he : ∀ z, f (1 - Complex.cos z) = L z) :
    iteratedDeriv 2 L 0 = deriv f 0 := by
  let p (z : ℂ) := 1 - Complex.cos z
  have hd (z : ℂ) : HasDerivAt p (Complex.sin z) z := by
    simpa only [neg_neg] using (Complex.hasDerivAt_cos z).const_sub 1
  have h₁ : deriv L = fun z => deriv f (p z) * Complex.sin z := by
    rw [show L = f ∘ p from (funext he).symm]
    exact funext fun z =>
      (((hf _ (mem_univ _)).differentiableAt.hasDerivAt).comp z (hd z)).deriv
  have h₂ : DifferentiableAt ℂ (deriv f ∘ p) 0 :=
    (hf.deriv _ (mem_univ _)).differentiableAt.comp 0 (hd _).differentiableAt
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, h₁]
  have hm := (h₂.hasDerivAt.mul (Complex.hasDerivAt_sin 0)).deriv
  change deriv ((deriv f ∘ p) * Complex.sin) 0 = _
  rw [hm]
  simp [p]

private theorem log_deriv (hf : AnalyticOnNhd ℂ f Set.univ)
    (h₀ : f 0 ≠ 0) (hK : deriv f 0 = -(K : ℂ) * f 0) :
    HasDerivAt (fun t : ℝ => log ‖f t / f 0‖) (-K) 0 := by
  have hg : HasDerivAt (fun z => f z / f 0) (-(K : ℂ)) 0 := by
    refine ((hf 0 (mem_univ _)).differentiableAt.hasDerivAt.div_const _).congr_deriv ?_
    rw [hK, mul_div_cancel_right₀ _ h₀]
  have hh := hg.clog (by rw [div_self h₀]; exact Complex.one_mem_slitPlane)
  rw [div_self h₀, div_one, ← Complex.ofReal_zero] at hh
  simpa only [Complex.log_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_zero] using
    hh.real_of_complex

theorem log_quarter_le (hf : AnalyticOnNhd ℂ f Set.univ)
    (hl : Located f) (hg : Growth f) (hK : deriv f 0 = -(K : ℂ) * f 0) :
    log ‖f 0‖ - log ‖f 1‖ ≤ 2 * K := by
  have h₀ : f 0 ≠ 0 := by simpa using hl.ne zero_le_one
  have ht := ((log_deriv hf h₀ hK).tendsto_slope_zero_right.neg).const_mul 2
  rw [neg_neg] at ht
  apply ge_of_tendsto ht
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hb := quarter_le hf hl hg ht.1.le ht.2
  simp only [smul_eq_mul, zero_add, Complex.ofReal_zero, div_self h₀, norm_one, log_one,
    sub_zero, norm_div, log_div (norm_ne_zero_iff.mpr (hl.ne ht.2)) (norm_ne_zero_iff.mpr h₀)]
  have hp := ht.1
  field_simp
  linarith only [hb]

theorem orthogonal_le (hf : AnalyticOnNhd ℂ f Set.univ)
    (he : ∀ z, f (1 - Complex.cos z) = L z)
    (hl : Located f) (hg : Growth f)
    (hK : iteratedDeriv 2 L 0 = -(K : ℂ) * L 0) :
    ‖L 0‖ ≤ exp (2 * K) * ‖L (π / 2)‖ := by
  have h₀ : f 0 = L 0 := by simpa using he 0
  have h₁ : f 1 = L (π / 2) := by simpa using he (π / 2)
  have hkn : deriv f 0 = -(K : ℂ) * f 0 := by
    rw [← second_angle hf he, hK, h₀]
  have hn₀ : f 0 ≠ 0 := by simpa using hl.ne zero_le_one
  have hn₁ : f 1 ≠ 0 := by simpa using hl.ne (t := 1) le_rfl
  have h := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp (log_quarter_le hf hl hg hkn))
  rw [exp_log (norm_pos_iff.mpr hn₀), exp_add, exp_log (norm_pos_iff.mpr hn₁), h₀, h₁] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
