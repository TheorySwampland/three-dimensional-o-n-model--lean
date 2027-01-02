module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Summation
import Mathlib.Analysis.Complex.Schwarz

/-! Use a single small circle to compare the measured series at each real argument with its constant term, allowing the input to vary with that argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading

open Finset Filter Metric
open scoped Classical Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : ℕ → E} {C H s t : ℝ} {m : ℕ}

set_option maxHeartbeats 800000

theorem variation {f : ℝ → ℂ → ℂ} (hs : 0 < s)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableOn ℂ (f t) (ball 0 s) ∧
      ∀ z ∈ ball (0:ℂ) s, ‖f t z‖ ≤ C) :
    Tendsto (fun t : ℝ => f t t - f t 0) (𝓝 0) (𝓝 0) := by
  have h₁ : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using Complex.continuous_ofReal.tendsto (0:ℝ)
  have h₂ : Tendsto (fun t : ℝ => ‖(t:ℂ)‖*((C+C)/s)) (𝓝 0) (𝓝 0) := by
    simpa using h₁.norm.mul_const ((C+C)/s)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) ?_ h₂
  filter_upwards [hf,h₁.eventually (ball_mem_nhds _ hs)] with t ht h
  have hm : Set.MapsTo (f t) (ball 0 s) (closedBall (f t 0) (C+C)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (ht.2 z hz) (ht.2 0 (mem_ball_self hs)))
  rw [← sub_smul_dslope (f t) 0 (t:ℂ),sub_zero,norm_smul]
  exact mul_le_mul_of_nonneg_left (Complex.norm_dslope_le_div_of_mapsTo_ball ht.1 hm h)
    (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading
end
