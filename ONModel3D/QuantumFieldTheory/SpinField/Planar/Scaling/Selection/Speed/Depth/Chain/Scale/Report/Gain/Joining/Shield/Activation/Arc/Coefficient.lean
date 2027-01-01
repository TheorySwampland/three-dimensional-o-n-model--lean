module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Convolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Velocity
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Keep the real expansion at an arbitrary center. A scalar measurement can be differentiated after extracting the table coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Finset Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Residue (Expands coeffApply)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a : Wide} {B t : ℝ} {X : Finset Site} {D : Record F W η θ B X}
    {T : Wide → ℝ → Table.Map W}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E}

def coeff (t : ℝ) (f : ℝ → E) : ℕ → E :=
  if h : AnalyticAt ℝ f t then h.choose.coeff else 0

theorem expands (hf : AnalyticAt ℝ f t) :
    Expands (fun z => f (t+z)) (coeff t f) := by
  rw [coeff,dite_eq_left hf]
  exact hasFPowerSeriesAt_iff.mp hf.choose_spec

theorem zero (hf : AnalyticAt ℝ f t) : coeff t f 0 = f t := by
  rw [coeff,dite_eq_left hf]
  exact hf.choose_spec.coeff_zero (fun _ => 1)

variable [CompleteSpace E]

theorem derivative (hf : AnalyticAt ℝ f t) :
    Expands (fun z => deriv f (t+z)) (fun i => (i+1) • coeff t f (i+1)) := by
  obtain ⟨r,hr⟩ := hf.choose_spec
  rw [coeff,dite_eq_left hf]
  filter_upwards [hasFPowerSeriesAt_iff.mp hr.fderiv.hasFPowerSeriesAt] with z hz
  simpa only [ContinuousLinearMap.apply_apply,_root_.smul_apply,
    FormalMultilinearSeries.derivSeries_coeff_one,fderiv_apply_one_eq_deriv] using
    (ContinuousLinearMap.apply ℝ E (1:ℝ)).hasSum hz

theorem measured (hf : AnalyticAt ℝ f t) (L : E →L[ℝ] ℝ) :
    Expands (fun z => deriv (L ∘ f) (t+z))
      (fun i => ((i+1:ℕ):ℝ) * L (coeff t f (i+1))) := by
  have ht : Tendsto (fun z : ℝ => t+z) (𝓝 0) (𝓝 t) := by
    simpa only [Pi.add_apply,id_eq,add_zero] using! (continuous_const (y := t) |>.add continuous_id).tendsto 0
  filter_upwards [(derivative hf).map L,ht.eventually hf.eventually_analyticAt] with z hz ha
  rw [(L.hasFDerivAt.comp_hasDerivAt _ ha.differentiableAt.hasDerivAt).deriv]
  simpa only [Function.comp_apply,map_nsmul,nsmul_eq_mul] using hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
