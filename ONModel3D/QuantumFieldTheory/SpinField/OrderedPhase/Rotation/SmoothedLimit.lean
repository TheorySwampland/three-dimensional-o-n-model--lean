module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.PairBound
import NonzeroQFT.RegularityMoment

/-! The cubically invariant mollifiers converge at Lebesgue points of
the displacement kernel. Beyond four radii the estimate for two
separated bumps applies to the same smearing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open Filter MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt shiftProbe)
open scoped Topology

variable {N : ℕ+} {μ : FieldLaw N} {b : SpinSpace N} {C : Point 2 → ℝ} {B : ℝ}

private theorem shifted_cubicBump (r : ℝ) (hr : 0 < r) (z : Point 2) :
    IsUnitBumpAt (shiftProbe z (cubicBump r hr)) z r := by
  simpa only [zero_add] using (isUnitBumpAt_cubicBump r hr).shift z

private theorem Represents.smoothed_eq_pair (h : Represents μ b C) (r : ℝ) (hr : 0 < r)
    (z : Point 2) :
    smoothed (fieldPair μ b) r hr z =
      ∫ p : Point 2 × Point 2, cubicBump r hr p.1 * shiftProbe z (cubicBump r hr) p.2 *
        C (p.2 - p.1) :=
  h _ _ (isUnitBumpAt_cubicBump r hr).hasCompactSupport (shifted_cubicBump r hr z).hasCompactSupport

theorem Represents.smoothed_limit (h : Represents μ b C) (hC : LocallyIntegrable C volume)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝 0)) :
    ∀ᵐ z ∂volume, Tendsto (fun n => smoothed (fieldPair μ b) (r n) (hr n) z) atTop (𝓝 (C z)) := by
  filter_upwards [ae_bump_limit hC] with z hz
  have hu := hz r hr ht (fun n => cubicBump (r n) (hr n))
    (fun n => shiftProbe z (cubicBump (r n) (hr n)))
    (fun n => isUnitBumpAt_cubicBump (r n) (hr n))
    (fun n => shifted_cubicBump (r n) (hr n) z)
    (fun n => cubicBump_le (r n) (hr n))
  exact hu.congr fun n => (h.smoothed_eq_pair (r n) (hr n) z).symm

theorem Represents.smoothed_bound (h : Represents μ b C)
    (hB : 0 ≤ B) (hb : ∀ᵐ z ∂volume, ‖C z‖ ≤ B / ‖z‖)
    {r : ℝ} (hr : 0 < r) {z : Point 2} (hz : 4 * r ≤ ‖z‖) :
    ‖smoothed (fieldPair μ b) r hr z‖ ≤ 2 * B / ‖z‖ := by
  rw [h.smoothed_eq_pair]
  exact norm_bump_pair_le hB hb hr hz (isUnitBumpAt_cubicBump r hr) (shifted_cubicBump r hr z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
