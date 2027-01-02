module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Match

/-! A denominator that is a unit of the measured jet is nonzero on the real germ. Division of the two actual pair readings therefore commutes with measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection

open Filter
open UniqueCFT.Rigidity.Arc (Jet)
open Acceleration.Start.Realization.Response (Matches)
open Shield.Frontier.Letter.Activation.Record
open scoped Topology

variable {n : ℕ} {f g : ℝ → ℝ} {a b z : Jet ℂ n}

theorem initial_ne (h : Matches g b) (hu : IsUnit b) : g 0 ≠ 0 := by
  have hx := (hu.map (Jet.constant ℂ n)).ne_zero
  rw [← h.jet,Acceleration.Start.Realization.Probe.jet,Selection.Valuation.constant_reduction,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    Acceleration.Start.Realization.Probe.series_at,Arc.zero h.analytic] at hx
  exact fun he => hx (by rw [he,Complex.ofReal_zero])

theorem quotient_product (hf : Matches f a) (hg : Matches g b) (hu : IsUnit b)
    (h : z*b = a) : Matches (fun t => f t / g t) z := by
  have he := initial_ne hg hu
  have ha : AnalyticAt ℝ (fun t => f t / g t) 0 := hf.analytic.div hg.analytic he
  refine ⟨ha,hu.mul_right_cancel ?_⟩
  rw [h,← hf.jet,← hg.jet,← Acceleration.Start.Realization.Probe.jet_mul ha hg.analytic]
  refine Acceleration.Start.Realization.Probe.jet_congr (ha.mul hg.analytic) hf.analytic ?_
  filter_upwards [hg.analytic.continuousAt.eventually_ne he] with t ht
  exact div_mul_cancel₀ _ ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection
end
