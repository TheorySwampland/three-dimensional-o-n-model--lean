module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Coefficient
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Equality of convergent real readings on any nontrivial sequence of physical samples fixes every insertion coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Filter
open Residue (Expands)
open scoped Topology
variable {f g : ℝ → ℝ} {u v : ℕ → ℝ} {c : ℝ} {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → ℝ}

theorem scalar_analytic (h : Expands f u) : AnalyticAt ℝ f 0 := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    fun k => ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (u k)
  have he (k : ℕ) : p.coeff k = u k := by simp [p,FormalMultilinearSeries.coeff]
  refine ⟨p,hasFPowerSeriesAt_iff.mpr ?_⟩
  simpa only [he,zero_add,Expands] using h

theorem scalar_sample (hx : Tendsto x l (𝓝[≠] 0))
    (hf : Expands f u) (hg : Expands g v) (he : ∀ᶠ i in l, f (x i) = c * g (x i)) (j : ℕ) :
    u j = c * v j := by
  have hp : Expands (fun t => c * g t) (fun k => c * v k) := by
    filter_upwards [hg] with t ht
    exact (ht.mul_left c).congr_fun fun k => mul_left_comm ..
  have h : f =ᶠ[𝓝 0] (fun t => c * g t) :=
    ((scalar_analytic hf).frequently_eq_iff_eventually_eq (scalar_analytic hp)).mp
      (hx.frequently he.frequently)
  exact congrFun (hf.unique hp h) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
