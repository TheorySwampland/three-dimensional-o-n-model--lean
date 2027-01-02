module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Stride
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Retain a common range for the loss, geometric rate and two-exterior exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Network Network.Flow Filter
open Network.Volume (unitVolume)
open scoped Topology Classical

variable {κ : Type} {F G : Frame κ} {d θ σ K ε : ℝ}

theorem threshold (hd : 3 < d) (hθ : 0 < θ) :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), (0 < σ ∧ 6*σ ≤ d-3 ∧ 6*σ ≤ 3+4*θ-3) ∧ σ ≤ 1/8 :=
  (Chamber.tolerance hd hθ).and
    ((eventually_le_nhds (by norm_num : (0:ℝ) < 1/8)).filter_mono nhdsWithin_le_nhds)

theorem scale (F : Frame κ) :
    ∀ᶠ k : ℕ in atTop, 24 ≤ F.period^k :=
  (tendsto_pow_atTop_atTop_of_one_lt F.period_gt).eventually (eventually_ge_atTop _)

theorem losses (F G : Frame κ) (K : ℝ) (hθ : 0 < θ) {η : Wide} (hη : 0 < η.val) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Margin F G K θ ε ∧ 32^3*(2*ε) ≤ η.val ∧
      ε * gapRate F.ratio.val * 8 * unitVolume < 1/4 := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := ((ht.mul_const (gapRate F.ratio.val)).mul_const 8).mul_const unitVolume
  rw [zero_mul,zero_mul,zero_mul] at hh
  have h₀ := (ht.const_mul 2).const_mul (32^3:ℝ)
  rw [mul_zero,mul_zero] at h₀
  exact (margins F G K hθ).and ((h₀.eventually_le_const hη).and
    (hh.eventually (gt_mem_nhds (by norm_num))))

theorem rates (hσ : 0 < σ) (he : 0 < ε) :
    ∀ᶠ ζ in 𝓝[>] (0:ℝ), 0 < ζ ∧ ζ ≤ σ ∧ ζ ≤ ε :=
  Filter.Eventually.and self_mem_nhdsWithin
    (((eventually_le_nhds hσ).filter_mono nhdsWithin_le_nhds).and
      ((eventually_le_nhds he).filter_mono nhdsWithin_le_nhds))

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
