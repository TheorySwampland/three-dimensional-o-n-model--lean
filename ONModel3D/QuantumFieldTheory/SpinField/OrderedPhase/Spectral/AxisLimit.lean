module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AxialProfile
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Scale
import Mathlib.Topology.Order.Monotone

/-! The right limit of the weighted axial profile is the infimum on the
open unit interval. Scaling the frequency by a fixed positive number
then gives the corresponding inverse-square profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open Filter Set QFTInfra.Foundation
open scoped Topology

variable {w : Point 2 → ℝ} {A : ℝ → ℝ}

def axialLimit (A : ℝ → ℝ) : ℝ :=
  sInf ((fun t : ℝ => t^2 * A t) '' Ioo 0 1)

private theorem weighted_lower (ha : Critical.AxialProfile w A) :
    0 ∈ lowerBounds ((fun t : ℝ => t^2 * A t) '' Ioo 0 1) := by
  rintro _ ⟨t,ht,rfl⟩
  exact mul_nonneg (sq_nonneg _) (ha.nonneg t ⟨ht.1,ht.2.le⟩)

theorem axialLimit_nonneg (ha : Critical.AxialProfile w A) : 0 ≤ axialLimit A :=
  le_csInf ((nonempty_Ioo.mpr zero_lt_one).image _) (weighted_lower ha)

theorem tendsto_axialLimit (ha : Critical.AxialProfile w A) :
    Tendsto (fun t => t^2 * A t) (𝓝[>] 0) (𝓝 (axialLimit A)) :=
  MonotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr zero_lt_one)
    (ha.weighted.mono fun _ ht => ⟨ht.1,ht.2.le⟩) ⟨0,weighted_lower ha⟩

theorem tendsto_scaled_profile (ha : Critical.AxialProfile w A) {R : ℕ → Scale}
    (hR : Tendsto R atTop atTop) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => (R n).val⁻¹ ^ 2 * A ((R n).val⁻¹ * s))
      atTop (𝓝 (axialLimit A / s ^ 2)) := by
  have hv : Tendsto (fun n => (R n).val⁻¹) atTop (𝓝 0) := vanishing_spacing hR
  have ht : Tendsto (fun n => (R n).val⁻¹ * s) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
      mul_pos (inv_pos.mpr (R n).property) hs⟩
    simpa only [zero_mul] using hv.mul_const s
  refine (((tendsto_axialLimit ha).comp ht).div_const (s^2)).congr fun n => ?_
  simp only [Function.comp_apply, mul_pow]
  rw [mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 hs.ne')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
