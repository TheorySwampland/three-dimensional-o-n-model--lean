module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Gaussian
import Mathlib.Tactic.Ring

/-! The orbit of the unshifted real row is determined by the same
primary coefficients used for the hyperboloid comparison. The two
Tomita equations are imposed after Gaussian smearing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open Filter Real
open scoped Topology

variable {a g : ℝ → ℂ} {d R C : ℝ}

structure RealRow (g a : ℝ → ℂ) : Prop where
  row : Moderate g
  moved : Moderate a
  hol : ∀ n, 0 < n → Differentiable ℂ (test g n)
  shift : ∀ n, 0 < n → ∀ z : ℂ, test a n z = test g n (z + π/2*Complex.I)
  real : ∀ n, 0 < n → ∀ z : ℂ, test g n (z + π*Complex.I) = test g n (z - π*Complex.I)

theorem RealRow.smeared (h : RealRow g a) (hb : ∀ t, ‖a t‖ ≤ C) (n : ℕ) (hn : 0 < n)
    (z w : ℂ) : test g n z = test g n w := by
  obtain ⟨B,hB⟩ := strip hb n (2*π)
  have hd : Differentiable ℂ (test a n) := by
    rw [show test a n = fun u => test g n (u + π/2*Complex.I) from funext (h.shift n hn)]
    exact (h.hol n hn).comp (differentiable_id.add_const _)
  have hp : Function.Periodic (test a n) ((2:ℂ)*π*Complex.I) := by
    apply period
    intro z
    rw [h.shift n hn,h.shift n hn,add_right_comm,show z - π*Complex.I + π/2*Complex.I = z + π/2*Complex.I - π*Complex.I by ring]
    exact h.real n hn _
  have he := constant pi_pos hd hp hB (z - π/2*Complex.I) (w - π/2*Complex.I)
  rwa [h.shift n hn,h.shift n hn,sub_add_cancel,sub_add_cancel] at he

theorem RealRow.fixed (h : RealRow g a) (hd : 0 < d) (hr : 0 < R)
    (hs : ∀ s, R ≤ |s| → ‖change a d s‖ ≤ C) :
    ∀ t, g t = a 0 ∧ a t = a 0 := by
  obtain ⟨B,hb⟩ := bounded h.moved.1 hd hr hs
  intro t
  have hx := approximate h.moved 0
  have hp := Real.sqrt_pos.mpr pi_pos
  constructor
  · refine smul_right_injective ℂ hp.ne' (tendsto_nhds_unique (approximate h.row t) ?_)
    apply hx.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [h.shift n hn]
    exact h.smeared hb n hn _ _
  refine smul_right_injective ℂ hp.ne' (tendsto_nhds_unique (approximate h.moved t) ?_)
  apply hx.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [h.shift n hn,h.shift n hn]
  exact h.smeared hb n hn _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
end
