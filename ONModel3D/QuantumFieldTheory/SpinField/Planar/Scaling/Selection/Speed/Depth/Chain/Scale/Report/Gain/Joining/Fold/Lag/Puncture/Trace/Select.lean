module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Route.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Estimate.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The gain exponent precedes every choice of the permitted cost per scale. The two physical comparison constants are common to all annuli. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace

open Real Filter WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Selection.Observation.Estimate
open TreeJet (Forward make_forward)
open scoped Classical

variable {ν : State} {m c : ℕ} {α C μ : ℝ}

theorem select (a : Growth ν α C) (hm : 1 < width m) (k : ℕ) :
    ∃ σ ∈ Set.Ioc (0:ℝ) 1, ∃ M N₁ : ℝ, Forward ν M ∧
    ∀ ε > (0:ℝ), ∃ w : Expense.Price ν m ε,
      18*M ≤ exp (ε*w.q) ∧ Single.Uniform ν w.exponent N₁ ∧
      ∃ D ≥ (16:ℝ), Estimate.Limit ν w.exponent σ k M N₁ (M*w.W) D := by
  obtain ⟨σ,hσ,hs⟩ := Estimate.end_gain a k
  obtain ⟨M,hM⟩ := make_forward a.free
  obtain ⟨N₁,hN,hU⟩ := Single.prediction_bound a
  refine ⟨σ,hσ,M,N₁,hM,fun ε he => ?_⟩
  obtain ⟨w,hw,_,hc⟩ := Route.choose a hm he M
  have hm' := zero_le_one.trans hM.1
  refine ⟨w,hc,?_⟩
  rw [hw]
  exact ⟨hU,hs M N₁ _ hm' hN.le (mul_nonneg hm' (zero_le_one.trans w.bound))⟩

theorem rate (hμ : 0 < μ) (c : ℕ) :
    ∃ ε > (0:ℝ), 4*ε*c ≤ μ/2 := by
  let ε := μ/(8*((c:ℝ)+1))
  have h : 0 < ε := by unfold ε; positivity
  have he : ε * (8*((c:ℝ)+1)) = μ := div_mul_cancel₀ _ (by positivity)
  exact ⟨ε,h,by linarith only [h,he]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace
end
