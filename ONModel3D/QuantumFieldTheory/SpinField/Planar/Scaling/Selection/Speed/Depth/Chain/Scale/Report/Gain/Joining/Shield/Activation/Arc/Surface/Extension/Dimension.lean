module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Lift

/-! Extend the common magnetic dimension and keep its real part at most one above the central value on the whole disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

variable {δ : ℝ → ℝ} {Δ : ℝ}

theorem dimension (h : AnalyticAt ℝ δ 0) (h₀ : δ 0 = Δ) :
    ∃ r > (0:ℝ), ∀ s > (0:ℝ), s ≤ r → ∃ d : Curve s,
      (∀ x : ℝ, |x| < s → read x d = δ x) ∧ ∀ z ∈ domain s, (point z d).re ≤ Δ + 1 := by
  obtain ⟨r,hr,_,_,_,hq⟩ := readings h
  obtain ⟨q,he,_⟩ := hq (ContinuousLinearMap.id ℝ ℝ)
  have hq₀ : (point 0 q).re = Δ := by
    have ha : read 0 q = δ 0 := he 0 (by simpa using hr)
    change (point ((0:ℝ):ℂ) q).re = δ 0 at ha
    rwa [Complex.ofReal_zero,h₀] at ha
  have hp : (point 0 q).re < Δ+1 := hq₀.trans_lt (lt_add_one _)
  have ht : Tendsto (fun z => (point z q).re) (𝓝 0) (𝓝 ((point 0 q).re)) :=
    Complex.continuous_re.continuousAt.tendsto.comp
      (regular q 0 (mem_ball_self hr)).continuousAt.tendsto
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp (ht.eventually (gt_mem_nhds hp))
  refine ⟨min r b,lt_min hr hb,fun s hs hsr => ?_⟩
  obtain ⟨hsr,hsb⟩ := le_min_iff.mp hsr
  refine ⟨narrow hs hsr q,fun x hx => ?_,fun z hz => ?_⟩
  · exact (narrow_read hs hsr q hx).trans (he x (hx.trans_le hsr))
  rw [narrow_point hs hsr q hz]
  exact le_of_lt (hb' (ball_subset_ball hsb hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
