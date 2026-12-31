module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Result
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Freeze all linear maps at the base parameter. For a stationary
law joint strict differentiability at one point supplies every
nonlinear tolerance after the block size has been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem slice {f : P → U → E} {F : P × U →L[ℝ] E}
    (hf : HasStrictFDerivAt (Function.uncurry f) F 0) {η : ℝ} (hη : 0 < η) :
    ∃ r > (0:ℝ), ∀ᶠ t in 𝓝 (0:P), ∀ x, ‖x‖ ≤ r → ∀ y, ‖y‖ ≤ r →
      ‖f t x - f t y - F (0,x-y)‖ ≤ η*‖x-y‖ := by
  have hh := hf.isLittleO.def hη
  rw [nhds_prod_eq,Filter.Eventually,mem_prod_same_iff] at hh
  obtain ⟨s,hs,hh⟩ := hh
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r/2,half_pos hr,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:P) hr] with t ht x hx y hy
  rw [Metric.mem_ball,dist_zero_right] at ht
  have hu (u : U) (hu : ‖u‖ ≤ r/2) : (t,u) ∈ s := by
    apply hr'
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt ht (hu.trans_lt (half_lt_self hr))
  have he := hh (Set.mk_mem_prod (hu x hx) (hu y hy))
  change ‖f t x - f t y - F (t-t,x-y)‖ ≤ η*‖(t-t,x-y)‖ at he
  simpa only [sub_self,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using he

private theorem initial_bound {f : P → U → E} {F : P × U →L[ℝ] E}
    (hf : HasStrictFDerivAt (Function.uncurry f) F 0) (hz : f 0 0 = 0) :
    ∃ L > (0:ℝ), ∀ᶠ t in 𝓝 (0:P), ‖f t 0‖ ≤ L*‖t‖ := by
  obtain ⟨L,hL,hh⟩ := hf.isBigO_sub.exists_pos
  have ht : Tendsto (fun t : P => ((t,(0:U)),(0 : P × U))) (𝓝 0) (𝓝 (0,0)) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
  refine ⟨L,hL,?_⟩
  filter_upwards [ht.eventually hh.bound] with t he
  change ‖f t 0 - f 0 0‖ ≤ L*‖(t,(0:U)) - 0‖ at he
  simpa only [hz,sub_zero,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] using he

variable {d : Data E U} {start : P → U → E} {advance : P → E → E}

theorem stationary (hb : d.Bounds C b D γ)
    {J : P × U →L[ℝ] E} {A : P × E →L[ℝ] E}
    (hi : HasStrictFDerivAt (Function.uncurry start) J 0)
    (ha : HasStrictFDerivAt (Function.uncurry advance) A 0)
    (hj : ∀ x, J (0,x) = d.J x) (he : ∀ j x, A (0,x) = d.A j x)
    (hz : start 0 0 = 0) (hu : ∀ᶠ t in 𝓝 (0:P), advance t 0 = 0) :
    ∃ L, Input C b D γ L (fun _ => d) start (fun t _ => advance t) := by
  obtain ⟨L,hL,hf⟩ := initial_bound hi hz
  refine ⟨L,hL,.of_forall fun _ => hb,hf,fun η hη => ?_⟩
  obtain ⟨r,hr,h₁⟩ := slice hi hη
  obtain ⟨s,hs,h₂⟩ := slice ha hη
  refine ⟨min r s,lt_min hr hs,?_⟩
  filter_upwards [h₁,h₂,hu] with t h₁ h₂ ht
  refine ⟨fun _ => ht,fun x hx y hy => ?_,fun j x hx y hy => ?_⟩
  · rw [sub_sub_sub_comm,← map_sub,← hj]
    exact h₁ x (hx.trans (min_le_left _ _)) y (hy.trans (min_le_left _ _))
  rw [sub_sub_sub_comm,← map_sub,← he]
  exact h₂ x (hx.trans (min_le_right _ _)) y (hy.trans (min_le_right _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
