module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Extension
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Evaluate a bounded weakly differentiable family on a moving
vector. Only the scalar reading of its instantaneous tangent needs
continuity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℝ} {x y : E} {a t C : ℝ} {d : ℂ}
    {L D : ℝ → E →L[ℝ] ℂ}

theorem moving {f : ℝ → E} (hf : HasDerivAt f y a)
    (hL : ∀ᶠ b in 𝓝 a, ‖L b‖ ≤ C)
    (hd : HasDerivAt (fun b => L b (f a)) d a)
    (hc : ContinuousAt (fun b => L b y) a) :
    HasDerivAt (fun b => L b (f b)) (d + L a y) a := by
  have he : Tendsto (fun b => C*‖slope f a b-y‖) (𝓝[≠] a) (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using
      (((hasDerivAt_iff_tendsto_slope.mp hf).sub (tendsto_const_nhds (x := y))).norm.const_mul C)
  have hu : Tendsto (fun b => L b (slope f a b-y)) (𝓝[≠] a) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [hL.filter_mono nhdsWithin_le_nhds] with b hb
    exact ((L b).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have hv : Tendsto (fun b => L b (slope f a b)) (𝓝[≠] a) (𝓝 (L a y)) := by
    simpa only [map_sub,sub_add_cancel,zero_add] using
      hu.add (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ)))
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((hasDerivAt_iff_tendsto_slope.mp hd).add hv).congr fun b => ?_
  simp only [slope_def_module,map_smul,map_sub,← smul_add]
  rw [add_comm,sub_add_sub_cancel]

theorem tangent {W : Submodule ℝ E} (hw : IsClosed (W : Set E)) {f : ℝ → E}
    (hf : HasDerivAt f y a) (hm : ∀ᶠ b in 𝓝 a, f b ∈ W) : y ∈ W := by
  refine hw.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hf) ?_
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with b hb
  rw [slope_def_module]
  exact W.smul_mem _ (W.sub_mem hb hm.self_of_nhds)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity
end
