module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Entry

/-! Restrict a holomorphic entry to the real axis. A sampled identity with a second real analytic expression then holds on the entire common interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

theorem real_analytic (f : Curve r) (hx : |x| < r) :
    AnalyticAt ℝ (fun y => read y f) x :=
  (Complex.reCLM.analyticAt _).comp
    ((regular f _ (on_axis hx)).restrictScalars.comp (Complex.ofRealCLM.analyticAt x))

theorem read_interval {ι : Type*} {ℓ : Filter ι} [ℓ.NeBot] {u : ι → ℝ}
    {f : Curve r} {g : ℝ → ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (hu : Tendsto u ℓ (𝓝[≠] 0))
    (hg : ∀ y ∈ ball 0 s, AnalyticAt ℝ g y)
    (he : ∀ᶠ i in ℓ, read (u i) f = g (u i)) :
    Set.EqOn (fun y => read y f) g (ball 0 s) := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun y hy => real_analytic f ?_) hg (convex_ball (0:ℝ) s).isPreconnected
    (mem_ball_self hs) (hu.frequently he.frequently)
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hy
  exact hy.trans_le hsr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
