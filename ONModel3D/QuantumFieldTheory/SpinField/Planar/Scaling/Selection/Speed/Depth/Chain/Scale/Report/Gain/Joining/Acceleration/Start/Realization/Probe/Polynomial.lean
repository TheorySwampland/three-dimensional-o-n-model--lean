module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Line
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Read an analytic real germ as a complex jet, coefficient by coefficient. The chart, derivative and products all use the Taylor parameter at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open Selection.Valuation (reduction dot_reduction project_reduction)
open Shield.Frontier.Letter.Activation.Record.Arc (coeff expands derivative)
open Residue (Expands coeffApply)
open Filter Finset
open scoped Classical Topology

variable {ι : Type} [Fintype ι] {n : ℕ} {f g : ℝ → ℝ}

def series (f : ℝ → ℝ) : PowerSeries ℂ :=
  PowerSeries.mk fun i => ((coeff 0 f i : ℝ) : ℂ)

def jet (n : ℕ) (f : ℝ → ℝ) := reduction n (series f)

theorem series_at (i : ℕ) : PowerSeries.coeff i (series f) = ((coeff 0 f i : ℝ) : ℂ) :=
  PowerSeries.coeff_mk _ _

theorem jet_top : top n (jet n f) = coeff 0 f n := by
  rw [jet,top_reduction,series_at,Complex.ofReal_re]

theorem jet_project : Jet.project n (jet (n+1) f) = jet n f :=
  project_reduction _ _

theorem jet_congr (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h : f =ᶠ[𝓝 0] g) : jet n f = jet n g := by
  have he := (expands hf).unique (expands hg) (by simpa only [zero_add] using h)
  rw [jet,jet,series,series,he]

theorem jet_deriv (hf : AnalyticAt ℝ f 0) : Jet.dot n (jet (n+1) f) = jet n (deriv f) := by
  rw [jet,jet,dot_reduction]
  apply congrArg (reduction n)
  ext i
  have he := congrFun ((expands hf.deriv).unique (derivative hf) .rfl) i
  rw [PowerSeries.coeff_derivative,series_at,series_at,he,nsmul_eq_mul,mul_comm]
  simp

theorem jet_mul (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    jet n (fun t => f t * g t) = jet n f * jet n g := by
  have hx := ((expands hf).map (ContinuousLinearMap.lsmul ℝ ℝ)).apply (expands hg)
  have he := (expands (hf.mul hg)).unique hx .rfl
  change coeff 0 (fun t => f t * g t) = _ at he
  rw [jet,jet,jet,← map_mul]
  apply congrArg (reduction n)
  ext i
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    series_at,he]
  simp only [coeffApply,Function.comp_apply,ContinuousLinearMap.lsmul_apply,
    smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,series_at]

theorem jet_sum {h : ι → ℝ → ℝ} (hh : ∀ i, AnalyticAt ℝ (h i) 0) :
    jet n (fun t => ∑ i, h i t) = ∑ i, jet n (h i) := by
  have hx : Expands (fun t : ℝ => ∑ i, h i (0+t)) (fun j => ∑ i, coeff 0 (h i) j) := by
    filter_upwards [eventually_all.mpr fun i => expands (hh i)] with t ht
    simpa only [smul_sum] using hasSum_sum (s := univ) (fun i _ => ht i)
  have he := (expands (Finset.analyticAt_fun_sum univ fun i _ => hh i)).unique hx .rfl
  simp only [jet,← map_sum]
  apply congrArg (reduction n)
  ext i
  rw [map_sum,series_at,he,Complex.ofReal_sum]
  exact sum_congr rfl fun j _ => (series_at _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe
end
