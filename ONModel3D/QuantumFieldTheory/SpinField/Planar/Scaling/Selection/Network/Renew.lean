module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew.Resolvent
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Near zero the ordinary and marked chains sum to their respective
resolvents by the norm-convergent geometric series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew

open Filter
open scoped Ring Topology

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem near_zero (A R : X →L[𝕜] X) :
    ∀ᶠ z : 𝕜 in 𝓝 0, ‖z • A‖ < 1 ∧ ‖R*(z • A)‖ < 1 := by
  have hA : Continuous (fun z : 𝕜 => z • A) := continuous_id.smul continuous_const
  have hR : Continuous (fun z : 𝕜 => R*(z • A)) := continuous_const.mul hA
  have h₁ : Tendsto (fun z : 𝕜 => ‖z • A‖) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul,norm_zero] using (hA.tendsto 0).norm
  have h₂ : Tendsto (fun z : 𝕜 => ‖R*(z • A)‖) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul,mul_zero,norm_zero] using (hR.tendsto 0).norm
  exact (h₁.eventually_lt_const zero_lt_one).and (h₂.eventually_lt_const zero_lt_one)

variable [CompleteSpace X]

/-- The ordinary powers sum to the full resolvent at a small scalar step. -/
theorem hasSum_unmarked (A : X →L[𝕜] X) (z : 𝕜) (h : ‖z • A‖ < 1) :
    HasSum (fun n : ℕ => z^n • A^n) (1-z • A)⁻¹ʳ := by
  simpa only [smul_pow] using hasSum_geom_series_inverse (z • A) h

/-- The marked chain of length (n+1) is weighted by (z^{n+1}). -/
theorem hasSum_marked (A R : X →L[𝕜] X) (z : 𝕜) (h : ‖R*(z • A)‖ < 1) :
    HasSum (fun n : ℕ => z^(n+1) • marked A R n) (markedSum R (z • A)) := by
  have hs := (hasSum_geom_series_inverse (R*(z • A)) h).mul_left (z • A)
  have he : (fun n : ℕ => (z • A)*(R*(z • A))^n) =
      fun n => z^(n+1) • marked A R n := by
    funext n
    rw [marked,mul_smul_comm z R A,smul_pow,smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ']
  rw [he] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew
end
