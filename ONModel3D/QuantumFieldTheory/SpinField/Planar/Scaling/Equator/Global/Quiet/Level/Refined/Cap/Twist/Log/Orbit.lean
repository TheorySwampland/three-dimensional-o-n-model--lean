module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Gaussian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Orbit
import Mathlib.Tactic.Ring

/-! The real-row argument survives any logarithmic losses in the
discrete geometry, since they are eventually smaller than the
square root of the absolute comparison parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log

open Filter Real
open scoped Topology

variable {a g : ℝ → ℂ} {d R B : ℝ}

theorem smeared (h : RealRow g a) (hb : ∀ t, ‖a t‖ ≤ B * exp (|t|/2))
    (hp : 0 ≤ B) (n : ℕ) (hn : 0 < n) (z w : ℂ) : test g n z = test g n w := by
  obtain ⟨C,hC⟩ := strip hb hp hn (2*(2*π))
  have hd : Differentiable ℂ (test a n) := by
    rw [show test a n = fun u => test g n (u + π/2*Complex.I) from funext (h.shift n hn)]
    exact (h.hol n hn).comp (differentiable_id.add_const _)
  have ht : Function.Periodic (test a n) ((2:ℂ)*π*Complex.I) := by
    apply period
    intro z
    rw [h.shift n hn,h.shift n hn,add_right_comm,
      show z - π*Complex.I + π/2*Complex.I = z + π/2*Complex.I - π*Complex.I by ring]
    exact h.real n hn _
  have he := rigid hd ht hC (z - π/2*Complex.I) (w - π/2*Complex.I)
  rwa [h.shift n hn,h.shift n hn,sub_add_cancel,sub_add_cancel] at he

theorem fixed (h : RealRow g a) (hd : 0 < d) (hr : 0 < R)
    (hs : ∀ s, R ≤ |s| → ‖change a d s‖ ≤ √|s|) :
    ∀ t, g t = a 0 ∧ a t = a 0 := by
  obtain ⟨B,hB,hb⟩ := bound h.moved.1 hd hr hs
  intro t
  have hx := approximate h.moved 0
  have hp := Real.sqrt_pos.mpr pi_pos
  constructor
  · refine smul_right_injective ℂ hp.ne' (tendsto_nhds_unique (approximate h.row t) ?_)
    apply hx.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [h.shift n hn]
    exact smeared h hb hB n hn _ _
  refine smul_right_injective ℂ hp.ne' (tendsto_nhds_unique (approximate h.moved t) ?_)
  apply hx.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [h.shift n hn,h.shift n hn]
  exact smeared h hb hB n hn _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Log
end
