module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Julia.Definition
import Mathlib.Tactic

/-! Translation of the evaluation point commutes with the marked limit.
The same scalar factor cancels in every normalized derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response

open MeasureTheory MvPolynomial Filter LeeYang
open scoped Topology

variable {I : Type*} [Fintype I] {N : ℕ+} {a : Fin N}
    {x u v w e z : Axis I N → ℝ} {P : ℕ → MvPolynomial (Axis I N) ℝ}
    {H : (I → Spin N) → ℝ} {M r : ℝ}

theorem shifted {W : (I → Spin N) → ℂ} (h : Reads a x P W M) (hz : z none = 0) :
    Tendsto (fun n => (eval (x+z) (P n) : ℂ)) atTop
      (𝓝 (∫ σ, Complex.exp (signal a z σ) * W σ ∂prior I N)) := by
  have he : along (fun i => (x i : ℂ)) z 1 = fun i => ((x+z) i : ℂ) := by
    funext i
    simp [along]
  have ht := (h.uniform hz (r := 1) zero_le_one).tendsto_at (x := (1:ℂ)) (by simp)
  simpa only [he, complexEval, eval₂_ofReal, one_mul] using ht

private theorem density (s t : ℝ) (b : ℂ) :
    Complex.exp b * (Real.exp (s + t) : ℂ) =
      Complex.exp ((s:ℂ) + b) * (Real.exp t : ℂ) := by
  rw [Complex.ofReal_exp,Complex.ofReal_add,Complex.ofReal_exp,← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  ring

theorem shifted_partition (h : Reads a x P (fun σ => (Real.exp (H σ + r) : ℂ)) M)
    (hz : z none = 0) :
    Tendsto (fun n => (eval (x+z) (P n) : ℂ)) atTop
      (𝓝 (Z H (signal a z) * (Real.exp r : ℂ))) := by
  simpa only [Z, density, integral_mul_const] using shifted h hz

private theorem shifted_mark {Q : ℕ → MvPolynomial (Axis I N) ℝ}
    {X : (I → Spin N) → ℂ} {B : ℝ}
    (h : Reads a x P (fun σ => (Real.exp (H σ + r) : ℂ)) M)
    (hQ : Reads a x Q (fun σ => X σ * (Real.exp (H σ + r) : ℂ)) B)
    (hz : z none = 0) (hZ : Z H (signal a z) ≠ 0) :
    Tendsto (fun n => ((eval (x+z) (Q n) / eval (x+z) (P n) : ℝ) : ℂ)) atTop
      (𝓝 (avg H (signal a z) X)) := by
  have hr : (Real.exp r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos r).ne'
  have ht := shifted hQ hz
  have he (σ : I → Spin N) :
      Complex.exp (signal a z σ) * (X σ * (Real.exp (H σ + r) : ℂ)) =
      X σ * Complex.exp ((H σ:ℂ) + signal a z σ) * (Real.exp r : ℂ) := by
    rw [mul_left_comm, density, mul_assoc]
  simp_rw [he, integral_mul_const] at ht
  simpa only [avg, Complex.ofReal_div, mul_div_mul_right _ _ hr] using!
    ht.div (shifted_partition h hz) (mul_ne_zero hZ hr)

/-- At one endpoint the first derivative ratio and negative logarithmic
Hessian have limits along the same sequence of stable polynomials. -/
structure Endpoint (P : ℕ → MvPolynomial (Axis I N) ℝ) (x w e : Axis I N → ℝ)
    (a : Fin N) (H : (I → Spin N) → ℝ) (f : (I → Spin N) → ℂ) : Prop where
  nonzero : ∀ᶠ n in atTop, eval x (P n) ≠ 0
  slope : Tendsto (fun n => ((eval x (dir w (P n)) / eval x (P n) : ℝ) : ℂ)) atTop
    (𝓝 (avg H f (signal a w)))
  hessian : Tendsto (fun n => Julia.curvature (P n) x w e) atTop
    (𝓝 (curve H f (signal a w) (signal a e)).re)

theorem endpoint (h : Reads a x P (fun σ => (Real.exp (H σ + r) : ℂ)) M)
    (hw : w none = 0) (he : e none = 0) (hz : z none = 0) (hZ : Z H (signal a z) ≠ 0) :
    Endpoint P (x+z) w e a H (signal a z) := by
  have hp := shifted_partition h hz
  have hr : (Real.exp r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos r).ne'
  have hw' := shifted_mark h (h.differentiate hw) hz hZ
  have he' := shifted_mark h (h.differentiate he) hz hZ
  have hwe := (h.differentiate hw).differentiate he
  simp only [← mul_assoc] at hwe
  have hwe' := shifted_mark h hwe hz hZ
  refine ⟨(hp.eventually_ne (mul_ne_zero hZ hr)).mono
    (fun _ hn => Complex.ofReal_ne_zero.mp hn), hw', ?_⟩
  have ht := (Complex.continuous_re.tendsto _).comp ((hw'.mul he').sub hwe')
  simpa only [Function.comp_def, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.ofReal_re, Julia.curvature, curve] using ht

theorem signal_zero (I : Type*) [Fintype I] (a : Fin N) :
    signal (I := I) a 0 = 0 := by
  funext σ
  simp [signal_eq_sum]

theorem endpoint_zero (h : Reads a x P (fun σ => (Real.exp (H σ + r) : ℂ)) M)
    (hH : Continuous H) (hw : w none = 0) (he : e none = 0) :
    Endpoint P x w e a H 0 := by
  have hZ : Z H (signal a 0) ≠ 0 := by rw [signal_zero]; exact Z_zero_ne hH
  simpa only [add_zero, signal_zero] using endpoint h hw he (z := 0) rfl hZ

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Response
end
