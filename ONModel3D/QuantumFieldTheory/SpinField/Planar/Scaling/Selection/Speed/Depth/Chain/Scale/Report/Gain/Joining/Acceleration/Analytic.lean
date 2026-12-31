module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Family
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! At a stationary analytic input, only the readout, section
and backward map require separate complex-linearity checks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Metric

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

variable [NormedSpace ℂ E] [NormedSpace ℂ U] [CompleteSpace E] [CompleteSpace U]
    {d : Data E U} {start : ℂ → U → E} {advance : ℂ → E → E}

omit [NormedSpace ℝ U] [NormedSpace ℝ E] [CompleteSpace U] in
private theorem extension {f : ℂ → U → E} (hf : AnalyticAt ℂ (Function.uncurry f) 0) :
    ∃ a > (0:ℝ), ∀ s ≤ a, ∀ r ≤ a, Within s r f := by
  obtain ⟨a,ha,hh⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  refine ⟨a/2,half_pos ha,fun s hs r hr => Within.joint ?_⟩
  rintro ⟨t,x⟩ ⟨ht,hx⟩
  rw [mem_ball,dist_zero_right] at ht
  rw [mem_closedBall,dist_zero_right] at hx
  have he : (t,x) ∈ ball (0 : ℂ × U) a := by
    rw [mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt ((ht.trans_le hs).trans (half_lt_self ha))
      ((hx.trans hr).trans_lt (half_lt_self ha))
  have hu : AnalyticAt ℂ (Function.uncurry f) (t,x) := hh he
  exact hu.differentiableAt.differentiableWithinAt

variable [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ U]

theorem analytic_family (hs : Budget M C b D γ) (hb : d.Bounds C b D γ)
    (hi : AnalyticAt ℂ (Function.uncurry start) 0)
    (ha : AnalyticAt ℂ (Function.uncurry advance) 0)
    (hj : ∀ x, fderiv ℂ (Function.uncurry start) 0 (0,x) = d.J x)
    (he : ∀ j x, fderiv ℂ (Function.uncurry advance) 0 (0,x) = d.A j x)
    (hz : start 0 0 = 0) (hu : ∀ᶠ t in 𝓝 (0:ℂ), advance t 0 = 0)
    (hq : ∀ j, Differentiable ℂ (d.Q j)) (hv : ∀ j, Differentiable ℂ (d.S j))
    (hr : ∀ j, Differentiable ℂ (d.R j)) :
    ∃ L s r, Nonempty (Family M C b D γ L s r (fun _ => d) start (fun t _ => advance t)) := by
  obtain ⟨L,hL⟩ := stationary hb (hi.hasStrictFDerivAt.restrictScalars ℝ)
    (ha.hasStrictFDerivAt.restrictScalars ℝ) hj he hz hu
  have hJ : Differentiable ℂ d.J := by
    rw [← funext hj]
    exact (fderiv ℂ (Function.uncurry start) 0).differentiable.comp
      ((differentiable_const _).prodMk differentiable_id)
  have hA (j : ℕ) : Differentiable ℂ (d.A j) := by
    rw [← funext (he j)]
    exact (fderiv ℂ (Function.uncurry advance) 0).differentiable.comp
      ((differentiable_const _).prodMk differentiable_id)
  obtain ⟨a,ha,ha'⟩ := extension ha
  obtain ⟨u,hu,hu'⟩ := extension hi
  have hm := lt_min ha hu
  have hh : ∀ᶠ s in 𝓝[>] (0:ℝ),
      Holomorphic s (min a u) (fun _ => d) start (fun t _ => advance t) := by
    filter_upwards [(eventually_lt_nhds hm).filter_mono nhdsWithin_le_nhds] with s hs
    have hv' := min_le_left a u
    have hu'' := min_le_right a u
    exact ⟨fun j {_} hf => (hq j).comp_differentiableOn hf,
      fun j {_} hf => (hv j).comp_differentiableOn hf,
      fun j {_} hf => (hA j).comp_differentiableOn hf,
      fun j {_} hf => (hr j).comp_differentiableOn hf,
      fun {_} hf => hJ.comp_differentiableOn hf,
      hu' s (hs.le.trans hu'') _ hu'',fun _ => ha' s (hs.le.trans hv') _ hv'⟩
  obtain ⟨s,r,hp⟩ := hL.patch hs ⟨_,hm,hh⟩
  exact ⟨L,s,r,hp.family⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
