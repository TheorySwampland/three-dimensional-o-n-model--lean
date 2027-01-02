module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Kernel
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Extract a finite sum of charged scalar terms on the common accumulating set. Every analytic identity is tested on the same real trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Filter Finset
open Shield.Frontier.Letter.Activation.Record
open Residue (Expands)
open scoped Classical Topology

variable {E F I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F}
    {ℓ : Filter ℝ} [ℓ.NeBot]

theorem priced_coeff (hℓ : ℓ ≤ 𝓝[≠] (0:ℝ)) (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (P : E →L[ℝ] ℝ) (Q : F →L[ℝ] ℝ) (s : Finset I) (H : I → ℝ → ℝ)
    (hH : ∀ i ∈ s, AnalyticAt ℝ (H i) 0)
    (he : ∀ᶠ t in ℓ, P (f t) = Q (g t) + ∑ i ∈ s, H i t) (n : ℕ) :
    P (Arc.coeff 0 f n) = Q (Arc.coeff 0 g n) + ∑ i ∈ s, Arc.coeff 0 (H i) n := by
  have hh : Expands (fun t => ∑ i ∈ s, H i (0+t))
      (fun m => ∑ i ∈ s, Arc.coeff 0 (H i) m) := by
    filter_upwards [(eventually_all_finset s).mpr fun i hi => Arc.expands (hH i hi)] with t ht
    simpa only [smul_sum] using hasSum_sum (s := s) ht
  have ha : AnalyticAt ℝ (fun t => P (f t) - Q (g t)) 0 :=
    ((P.analyticAt _).comp hf).sub ((Q.analyticAt _).comp hg)
  have hb := Finset.analyticAt_fun_sum s hH
  have h₀ : (fun t => P (f t) - Q (g t)) =ᶠ[𝓝 0] fun t => ∑ i ∈ s, H i t := by
    refine (ha.frequently_eq_iff_eventually_eq hb).mp ?_
    refine (show Tendsto id ℓ (𝓝[≠] (0:ℝ)) from tendsto_id.mono_left hℓ).frequently ?_
    exact (he.mono fun _ h => sub_eq_iff_eq_add'.mpr h).frequently
  rw [← sub_eq_iff_eq_add']
  exact congrFun ((((Arc.expands hf).map P).sub ((Arc.expands hg).map Q)).unique hh
    (by simpa only [zero_add,Function.comp_apply] using h₀)) n

theorem moving_linear (hf : AnalyticAt ℝ f 0) (P : E →L[ℝ] F) (m : ℕ) :
    Arc.coeff 0 (fun t => P (f t)) m = P (Arc.coeff 0 f m) :=
  congrFun ((Arc.expands ((P.analyticAt _).comp hf)).unique ((Arc.expands hf).map P) .rfl) m

theorem moving_slope [CompleteSpace E] (hf : AnalyticAt ℝ f 0) (m : ℕ) :
    Arc.coeff 0 (deriv f) m = (m+1) • Arc.coeff 0 f (m+1) :=
  congrFun ((Arc.expands hf.deriv).unique (Arc.derivative hf) .rfl) m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
