module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe.Read

/-! Track the complete arc jet of a real expression, including equality on germs and the finite sums used by the physical equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response

open Letter.Period
open Letter.Period.Magnetic.Germ (sample specialize formal)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open Selection.Valuation (reduction)
open Shield.Frontier.Letter.Activation.Record.Arc (coeff expands)
open Network Network.Flow
open Filter MeasureTheory Finset
open scoped Classical Topology

variable {n : ℕ} {f g : ℝ → ℝ} {a b : Jet ℂ n}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

structure Matches (f : ℝ → ℝ) (a : Jet ℂ n) : Prop where
  analytic : AnalyticAt ℝ f 0
  jet : Probe.jet n f = a

namespace Matches

theorem top_eq (hf : Matches f a) : top n a = coeff 0 f n :=
  hf.jet ▸ Probe.jet_top

theorem congr (hf : Matches f a) (h : f =ᶠ[𝓝 0] g) (he : a = b) : Matches g b :=
  ⟨hf.analytic.congr h,
    (Probe.jet_congr (hf.analytic.congr h) hf.analytic h.symm).trans (hf.jet.trans he)⟩

theorem mul (hf : Matches f a) (hg : Matches g b) :
    Matches (fun t => f t * g t) (a*b) :=
  ⟨hf.analytic.mul hg.analytic,by rw [Probe.jet_mul hf.analytic hg.analytic,hf.jet,hg.jet]⟩

theorem add (hf : Matches f a) (hg : Matches g b) :
    Matches (fun t => f t + g t) (a+b) := by
  have ha := hf.analytic.add hg.analytic
  have h : Residue.Expands (fun t : ℝ => f (0+t) + g (0+t))
      (fun i => coeff 0 f i + coeff 0 g i) := by
    filter_upwards [expands hf.analytic,expands hg.analytic] with t h₁ h₂
    simpa only [smul_add] using h₁.add h₂
  have he := (expands ha).unique h .rfl
  change coeff 0 (fun t => f t + g t) = _ at he
  refine ⟨ha,?_⟩
  rw [← hf.jet,← hg.jet,Probe.jet,Probe.jet,Probe.jet,← map_add]
  apply congrArg (reduction n)
  ext i
  rw [map_add,Probe.series_at,Probe.series_at,Probe.series_at,he,Complex.ofReal_add]

theorem sub (hf : Matches f a) (hg : Matches g b) :
    Matches (fun t => f t - g t) (a-b) := by
  have ha := hf.analytic.sub hg.analytic
  have he := (expands ha).unique ((expands hf.analytic).sub (expands hg.analytic)) .rfl
  change coeff 0 (fun t => f t - g t) = _ at he
  refine ⟨ha,?_⟩
  rw [← hf.jet,← hg.jet,Probe.jet,Probe.jet,Probe.jet,← map_sub]
  apply congrArg (reduction n)
  ext i
  rw [map_sub,Probe.series_at,Probe.series_at,Probe.series_at,he,Complex.ofReal_sub]

theorem sum {ι : Type} [Fintype ι] {h : ι → ℝ → ℝ} {x : ι → Jet ℂ n}
    (hh : ∀ i, Matches (h i) (x i)) : Matches (fun t => ∑ i, h i t) (∑ i, x i) :=
  ⟨Finset.analyticAt_fun_sum univ fun i _ => (hh i).analytic,
    (Probe.jet_sum fun i => (hh i).analytic).trans (sum_congr rfl fun i _ => (hh i).jet)⟩

end Matches

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response
end
