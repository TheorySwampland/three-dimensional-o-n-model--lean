module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Coefficient
public import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At opposite imaginary points the odd Taylor coefficients cancel.
Each remaining term is a positive multiple of an alternating derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

variable {f : ℂ → ℂ}

def joint (f : ℂ → ℂ) (y : ℝ) (n : ℕ) : ℂ :=
  (n.factorial:ℂ)⁻¹ * ((I*y)^n * iteratedDeriv n f 0) +
    (n.factorial:ℂ)⁻¹ * ((-(I*y))^n * iteratedDeriv n f 0)

theorem joint_even (f : ℂ → ℂ) (y : ℝ) (k : ℕ) :
    joint f y (2*k) =
      (((2 * ((2*k).factorial:ℝ)⁻¹ * (y^2)^k) : ℝ) : ℂ) * alternate f k 0 := by
  have h : ((I*(y:ℂ))^2) = -1 * (y:ℂ)^2 := by rw [mul_pow,I_sq]
  rw [joint,pow_mul,pow_mul,neg_sq,h,alternate,mul_pow]
  push_cast
  ring

theorem joint_nonneg (h : LocalPositive (fun x : ℝ => f x))
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (y : ℝ) (n : ℕ) :
    0 ≤ (joint f y n).re := by
  obtain ⟨k,rfl|rfl⟩ := Nat.even_or_odd' n
  · rw [joint_even,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact mul_nonneg (by positivity) (h.alternate hf k).origin
  have hz : joint f y (2*k+1) = 0 := by
    rw [joint,pow_succ,pow_succ,pow_mul,pow_mul,neg_sq]
    ring
  simp only [hz,zero_re,le_refl]

theorem LocalPositive.diameter (h : LocalPositive (fun x : ℝ => f x))
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) {y : ℝ} (hy : |y| < 1) :
    0 ≤ (f (I*y) + f (-(I*y))).re := by
  have hz : I*(y:ℂ) ∈ Metric.ball (0:ℂ) 1 := by
    simpa only [Metric.mem_ball,dist_zero_right,norm_mul,norm_I,one_mul,norm_real,
      Real.norm_eq_abs] using hy
  have hn : -(I*(y:ℂ)) ∈ Metric.ball (0:ℂ) 1 := by
    simpa only [Metric.mem_ball,dist_zero_right,norm_neg] using hz
  have hd := hf.differentiableOn
  have ht : HasSum (joint f y) (f (I*y) + f (-(I*y))) := by
    unfold joint
    simpa only [sub_zero,smul_eq_mul,Pi.add_def] using!
      (Complex.hasSum_taylorSeries_on_ball hd hz).add
        (Complex.hasSum_taylorSeries_on_ball hd hn)
  exact ge_of_tendsto' (Complex.reCLM.hasSum ht).tendsto_sum_nat fun n =>
    Finset.sum_nonneg (fun i _ => joint_nonneg h hf y i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
