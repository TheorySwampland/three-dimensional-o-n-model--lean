module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Kelvin

/-! Use any measured weight with the prescribed real chart factors. The norm estimate is uniform over all decoded output spaces and all choices of chart. -/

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

variable {U : Type} [MeasurableSpace U] {K C H : ℝ}
    {a d : U → ℝ} {b : ℝ → Table.Map U}

theorem dilation (h : AnalyticAt ℝ Δ t) (hr : 0 < r)
    (hc : ∀ j, ‖coeff t (curve hr Δ t) j‖ ≤ C*H^j)
    (ha : Measurable a) (hd : Measurable d) (hd' : ∀ x, 0 < d x)
    (hK : 0 ≤ K) (hp : ∀ x, |a x| * exp (r*|log (d x)|) ≤ K)
    (he : ∀ᶠ s in 𝓝 t, ∀ x, b s x = a x * (d x)^(Δ s-Δ t)) :
    AnalyticAt ℝ b t ∧ ∀ j, ‖coeff t b j‖ ≤ K*C*H^j := by
  let l (x : U) := log (d x)
  have hl : Measurable l := hd.log
  let w := weight hr hK ha hl hp Δ t
  have hw : AnalyticAt ℝ w t := weight_analytic hr hK ha hl hp h
  have hw' : w =ᶠ[𝓝 t] b := by
    filter_upwards [positive_scale hr hK ha hl hp hd' (fun _ => rfl) h,he] with s hs hf
    exact Table.ext fun x => (hs x).trans (hf x).symm
  have hb := hw.congr hw'
  refine ⟨hb,fun j => ?_⟩
  have ht : Tendsto (fun z : ℝ => t+z) (𝓝 0) (𝓝 t) := by
    simpa only [Pi.add_apply,id_eq,add_zero] using! ((continuous_const (y := t)).add continuous_id).tendsto 0
  have hh := (expands hb).unique (expands hw) (ht.eventually hw'.symm)
  rw [hh]
  exact weight_bound hr hK ha hl hp h hc j

end Kelvin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface
end
