module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Decay
import Mathlib.Tactic.Ring

/-! The geometric refinement error and the Gaussian lift error tend to zero simultaneously. The finite cost may grow exponentially in the time cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy

open Filter Real
open scoped Topology

def error (A B D E d : ℝ) (n : ℝ → ℕ) (L : ℝ) :=
  162*exp (D*L+E)*Projection.budget 31 * (2*Cone.fee B d*exp (-Smear.rate d*L^2)) +
    A*(1/2:ℝ)^(n L)*(B*2^d+Cone.fee B d)

theorem limit {n : ℝ → ℕ} (hn : Tendsto n atTop atTop)
    {d : ℝ} (hd : 0 < d) (A B D E : ℝ) :
    Tendsto (error A B D E d n) atTop (𝓝 0) := by
  have h := (Smear.negligible_nat (Smear.rate_pos hd.le) D E 0).const_mul
    (162*Projection.budget 31 * (2*Cone.fee B d))
  have h' := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp hn).const_mul A
  have hh := h.add (h'.mul_const (B*2^d+Cone.fee B d))
  rw [mul_zero,mul_zero,zero_mul,zero_add] at hh
  refine hh.congr fun L => ?_
  unfold error
  simp only [Function.comp_apply,pow_zero]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
