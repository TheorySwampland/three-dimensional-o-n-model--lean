module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output.Band
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Rest.Response

/-! The ordinary covariance changes little under translations by a
sufficiently small fraction of the radius on a fixed band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output

open Finset MeasureTheory Filter
open Threshold (BoundaryState)
open Ratio (relative Steady Smooth)
open Backward.Double (band band_norm)
open Tensor (point)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {ε : ℝ}


/-- A common translation estimate before choosing the smoothing width. -/
theorem single_close (h : BoundaryState β ν) (hij : i ≠ j) (ha : Ratio.Far.Amplitude i j ν)
    (hf : Chain.IsFree i j ν) (hu : Steady i j ν) (k : ℕ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ x ∈ band k n, ∀ y : Site,
      ‖point (2 ^ n) (x - y)‖ ≤ ρ → |single i j ν n y - single i j ν n x| ≤ ε := by
  obtain ⟨B, hB, hb⟩ := band_bound h hij ha hu k
  obtain ⟨ρ, hρ, h1⟩ := Far.charge_shift hf.newton (Growth.axial_pos h hij)
    (a := ((2 : ℝ) ^ k)⁻¹) (b := 2 * 2 ^ k) (η := ε / B) (by positivity) (by positivity)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hb, dyadic.eventually h1] with n hn h2 x hx y hy
  have h3 := h2 (x - y) x hy (band_norm hx).1 (band_norm hx).2
  rw [sub_sub_cancel] at h3
  rw [single, single, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hn x hx).1 (by positivity : 0 ≤ ε / B)).trans_eq
    (div_mul_cancel₀ _ hB.ne')

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output
end
