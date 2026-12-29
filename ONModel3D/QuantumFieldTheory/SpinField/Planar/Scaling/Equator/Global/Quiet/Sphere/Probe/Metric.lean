module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A direct Hilbert space bound for the positive source weights.
Only one additional real exponential moment is used, so the result
applies to all finite positive cutoffs of a fixed background. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Filter MeasureTheory Real
open scoped Topology InnerProductSpace

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem scalar_le {x y : ℝ} (hy : y ≤ x) :
    (exp x - exp y)^2 ≤ (x-y)*(exp (2*x) - exp (2*y)) := by
  have hm := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,show x+(y-x) = y by ring] at hm
  have he : exp x - exp y ≤ (x-y)*(exp x + exp y) := by
    linarith only [hm,mul_nonneg (sub_nonneg.mpr hy) (exp_pos y).le]
  have ht := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (exp_le_exp.mpr hy))
  rw [two_mul,two_mul,exp_add,exp_add]
  linarith only [ht]

private theorem scalar (x y : ℝ) :
    (exp x - exp y)^2 ≤ (x-y)*(exp (2*x) - exp (2*y)) := by
  rcases le_total y x with h | h
  · exact scalar_le h
  · linarith only [scalar_le h]

theorem exp_distance {x y a b u v : Lp ℝ 2 μ}
    (ha : ⇑a =ᵐ[μ] fun ω => exp (x ω))
    (hb : ⇑b =ᵐ[μ] fun ω => exp (y ω))
    (hu : ⇑u =ᵐ[μ] fun ω => exp (2*x ω))
    (hv : ⇑v =ᵐ[μ] fun ω => exp (2*y ω)) :
    ‖a-b‖^2 ≤ ‖x-y‖ * (‖u‖+‖v‖) := by
  apply le_trans _ ((real_inner_le_norm (x-y) (u-v)).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le u v) (norm_nonneg _)))
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
  refine integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
  filter_upwards [Lp.coeFn_sub a b,Lp.coeFn_sub x y,Lp.coeFn_sub u v,ha,hb,hu,hv]
    with ω h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [Real.inner_apply,h₁,h₂,h₃,Pi.sub_apply,h₄,h₅,h₆,h₇]
  linarith only [scalar (x ω) (y ω)]

theorem exp_converges {x a u : ℕ → Lp ℝ 2 μ} {y b v : Lp ℝ 2 μ} {C : ℝ}
    (hx : Tendsto x atTop (𝓝 y)) (hC : ∀ n, ‖u n‖ ≤ C)
    (ha : ∀ n, ⇑(a n) =ᵐ[μ] fun ω => exp (x n ω))
    (hb : ⇑b =ᵐ[μ] fun ω => exp (y ω))
    (hu : ∀ n, ⇑(u n) =ᵐ[μ] fun ω => exp (2*x n ω))
    (hv : ⇑v =ᵐ[μ] fun ω => exp (2*y ω)) :
    Tendsto a atTop (𝓝 b) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he : Tendsto (fun n => ‖x n-y‖ * (C+‖v‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp hx).mul_const (C+‖v‖)
  have ht : Tendsto (fun n => ‖a n-b‖^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun n =>
      (exp_distance (ha n) hb (hu n) hv).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left (hC n) _) (norm_nonneg _))) he
  simpa only [sqrt_sq (norm_nonneg _),sqrt_zero] using ht.sqrt

theorem integral_converges {x : ℕ → Lp ℝ 2 μ} {y : Lp ℝ 2 μ}
    {f : ℕ → Ω → ℝ} {g h : Ω → ℝ}
    (hx : Tendsto x atTop (𝓝 y)) (hf : ∀ n, ⇑(x n) =ᵐ[μ] f n)
    (hg : ⇑y =ᵐ[μ] g) (hh : MemLp h 2 μ) :
    Tendsto (fun n => ∫ ω, h ω * f n ω ∂μ) atTop (𝓝 (∫ ω, h ω * g ω ∂μ)) := by
  have he {z : Lp ℝ 2 μ} {w : Ω → ℝ} (hw : ⇑z =ᵐ[μ] w) :
      ⟪z,hh.toLp h⟫_ℝ = ∫ ω, h ω * w ω ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw,hh.coeFn_toLp] with ω hw' hh'
    rw [Real.inner_apply,hw',hh',mul_comm]
  rw [← he hg]
  exact (hx.inner tendsto_const_nhds).congr fun n => he (hf n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
