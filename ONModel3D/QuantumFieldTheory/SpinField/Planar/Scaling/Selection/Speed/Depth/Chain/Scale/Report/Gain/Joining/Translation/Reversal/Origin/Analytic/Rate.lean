module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Coefficient
import Mathlib.Tactic.Positivity

/-! Use one convergent radius to bound every homogeneous coefficient of a real analytic table. Scalar readings inherit the same radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Filter Network Network.Flow
open Shield.Frontier.Letter.Activation.Record
open Residue (Expands)
open scoped Classical Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g : ℝ → ℝ} {C : ℝ}

theorem ray_bound (hs : AnalyticAt ℝ f 0) :
    ∃ C ≥ (1:ℝ), ∀ j, ‖Arc.coeff 0 f j‖ ≤ C^(1+j) := by
  have ha := (Arc.expands hs).absolute
  obtain ⟨z,hz,hne⟩ := ((ha.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
    self_mem_nhdsWithin).exists
  have h₀ : 0 < ‖z‖ := norm_pos_iff.mpr (show z ≠ 0 from hne)
  let C := ∑' j, ‖z^j • Arc.coeff 0 f j‖
  have hp : 0 ≤ C := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨max 1 (max C ‖z‖⁻¹),le_max_left ..,fun j => ?_⟩
  have he : ‖z‖^j * ‖Arc.coeff 0 f j‖ ≤ C := by
    rw [← norm_pow,← norm_smul]
    exact hz.le_tsum _ fun _ _ => norm_nonneg _
  rw [pow_add,pow_one]
  refine le_trans ?_ (mul_le_mul ((le_max_left C _).trans (le_max_right ..))
    (pow_le_pow_left₀ (inv_pos.mpr h₀).le ((le_max_right ..).trans (le_max_right ..)) j)
      (by positivity) (by positivity))
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀' (pow_pos h₀ _)]
  exact he

theorem ray_eval (hf : AnalyticAt ℝ f 0) (L : E →L[ℝ] ℝ)
    (he : g =ᶠ[𝓝 0] L ∘ f) (j : ℕ) :
    Arc.coeff 0 g j = L (Arc.coeff 0 f j) := by
  have hg : AnalyticAt ℝ g 0 := ((L.analyticAt _).comp hf).congr he.symm
  exact congrFun ((Arc.expands hg).unique ((Arc.expands hf).map L)
    (by simpa only [zero_add] using he)) j

theorem ray_mul {h : ℝ → ℝ} (h₀ : AnalyticAt ℝ h 0)
    (he : g =ᶠ[𝓝 0] fun t => C * h t) (j : ℕ) :
    Arc.coeff 0 g j = C * Arc.coeff 0 h j :=
  ray_eval h₀ (C • ContinuousLinearMap.id ℝ ℝ) he j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
