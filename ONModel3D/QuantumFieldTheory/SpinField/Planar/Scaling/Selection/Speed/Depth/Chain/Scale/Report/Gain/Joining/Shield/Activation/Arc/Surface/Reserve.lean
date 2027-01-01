module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Exponential

/-! Choose the coefficient budget once for the change in magnetic dimension. It is independent of the chart scale and of the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface

open Network Network.Flow Filter Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Residue (Expands)
open Real (exp log)
open scoped Classical Topology

variable {t r : ℝ} {Δ : ℝ → ℝ}

namespace Kelvin

def curve (hr : 0 < r) (Δ : ℝ → ℝ) (t s : ℝ) :=
  Kelvin.sum hr (Δ s - Δ t)

theorem curve_analytic (hr : 0 < r) (h : AnalyticAt ℝ Δ t) :
    AnalyticAt ℝ (curve hr Δ t) t :=
  (analytic hr).comp_of_eq (h.sub analyticAt_const) (sub_self _)

theorem curve_value (hr : 0 < r) (h : AnalyticAt ℝ Δ t) :
    ∀ᶠ s in 𝓝 t, ∀ x : ℝ, curve hr Δ t s x = exp (-(r*|x|)) * exp ((Δ s - Δ t)*x) := by
  have ht : Tendsto (fun s => Δ s - Δ t) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self] using h.continuousAt.tendsto.sub_const (Δ t)
  filter_upwards [ht.eventually (Metric.ball_mem_nhds (0:ℝ) hr)] with s hs x
  exact sum_value hr (show ‖Δ s - Δ t‖ < r by simpa using hs) x

theorem budget (hr : 0 < r) (h : AnalyticAt ℝ Δ t) :
    ∃ C H : ℝ, 0 ≤ C ∧ 1 ≤ H ∧
      ∀ j, ‖coeff t (curve hr Δ t) j‖ ≤ C * H^j := by
  have hs := (expands (curve_analytic hr h)).absolute
  obtain ⟨z,hz,hne⟩ := ((hs.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
    self_mem_nhdsWithin).exists
  have h₀ : 0 < ‖z‖ := norm_pos_iff.mpr (show z ≠ 0 from hne)
  let C := ∑' j, ‖z^j • coeff t (curve hr Δ t) j‖
  have hp : 0 ≤ C := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨C,max 1 ‖z‖⁻¹,hp,le_max_left ..,fun j => ?_⟩
  have he : ‖z‖^j * ‖coeff t (curve hr Δ t) j‖ ≤ C := by
    rw [← norm_pow,← norm_smul]
    exact hz.le_tsum _ fun _ _ => norm_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_pos.mpr h₀).le (le_max_right ..) j) hp)
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀' (pow_pos h₀ _)]
  exact he

end Kelvin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface
end
