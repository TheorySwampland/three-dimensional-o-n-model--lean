module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Kernel
import Mathlib.Tactic.Ring

/-! Local positivity gives every alternating derivative sign,
even though the interval may shrink with the order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

variable {f : ℂ → ℂ}

theorem LocalPositive.origin {g : ℝ → ℂ} (h : LocalPositive g) : 0 ≤ (g 0).re := by
  obtain ⟨δ,hδ,hp⟩ := h
  simpa using hp Unit (fun _ => 1) (fun _ => 0) (by simpa using hδ)

def alternate (f : ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (-1:ℂ)^n * iteratedDeriv (2*n) f z

theorem alternate_succ (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    alternate f (n+1) z = -deriv (deriv (alternate f n)) z := by
  unfold alternate
  simp only [mul_add,mul_one,iteratedDeriv_succ,deriv_const_mul_field',pow_succ]
  ring

theorem LocalPositive.alternate (h : LocalPositive (fun x : ℝ => f x))
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (n : ℕ) :
    LocalPositive (fun x => Angle.alternate f n x) := by
  induction n with
  | zero => simpa only [Angle.alternate,pow_zero,one_mul,mul_zero,iteratedDeriv_zero] using h
  | succ n ih =>
    simp_rw [alternate_succ]
    apply ih.second
    intro x hx
    have hz : (x:ℂ) ∈ Metric.ball (0:ℂ) 1 := by
      simpa only [Metric.mem_ball,dist_zero_right,norm_real,Real.norm_eq_abs] using hx
    unfold Angle.alternate
    rw [iteratedDeriv_eq_iterate]
    exact analyticAt_const.mul ((hf _ hz).iterated_deriv (2*n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
