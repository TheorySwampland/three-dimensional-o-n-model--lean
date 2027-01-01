module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Advance

/-! The delayed coordinate is bijective already at the origin.
Removing the contour weight gives the actual low radial operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (m : Panel h p H U)

local notation "E" => Mass F u
local notation "V" => (κ → ℝ)

variable [CompleteSpace H]

theorem previous_unit : IsUnit (previous (probe m) (central m) m.S) := by
  let : FiniteDimensional ℝ U := m.finite
  let M := previous (probe m) (central m) m.S
  have he : Function.LeftInverse ((m.a*γ) • lowMap m) M := fun z =>
    congrArg (fun J : U →L[ℝ] U => J z) (advance_previous m)
  have hs : Function.Surjective M :=
    (LinearMap.injective_iff_surjective (f := M.toLinearMap)).mp he.injective
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨he.injective,hs⟩

theorem low_reference :
    (m.a*γ)⁻¹ • transfer (probe m) (central m) m.S = lowMap m := by
  let M := previous (probe m) (central m) m.S
  have hu : IsUnit M := previous_unit m
  have he : (m.a*γ) • lowMap m = M⁻¹ʳ := by
    calc
      _ = ((m.a*γ) • lowMap m) * (M*M⁻¹ʳ) := by rw [Ring.mul_inverse_cancel _ hu,mul_one]
      _ = M⁻¹ʳ := by rw [← mul_assoc,show ((m.a*γ) • lowMap m) * M = 1 from
        advance_previous m,one_mul]
  rw [transfer,now_base,mul_one]
  change (m.a*γ)⁻¹ • M⁻¹ʳ = _
  rw [← he,inv_smul_smul₀ (mul_pos m.positive h.radius).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
