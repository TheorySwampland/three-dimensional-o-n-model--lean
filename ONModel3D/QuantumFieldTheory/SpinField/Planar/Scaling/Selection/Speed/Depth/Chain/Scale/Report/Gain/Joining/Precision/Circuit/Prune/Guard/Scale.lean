module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Layout

/-! Nonnegative scaling preserves the support of every field test and multiplies its forest bound by the same scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open Finset Filter MeasureTheory Network
open Reference Recovery.Letter
open Depth.Radial.Magnetic.Word.Restore.Product
open Shield.Raw.Gate (discount discount_value)
open scoped Classical

variable {μ : FieldLaw 2} {U : Set Volume.Space} {X Y : Field 2 → ℝ}
    {D : Type} [Fintype D] {V : Reader (D × Tag.Bits)}
    {R : Spot → Prop} {δ t K s η a b c d : ℝ} {ht : 100 ≤ s}

local notation "P₀" => guardedLayout R μ V δ t K ht η a
local notation "ν₀" => discount μ.toMeasure d

theorem Bound.scale (h : Bound P₀ ν₀ U X b) (hc : 0 ≤ c) :
    Bound P₀ ν₀ U (c • X) (c*b) := by
  refine ⟨mul_nonneg hc h.nonneg,?_,?_⟩
  · refine ⟨h.test.1.scale c,?_,measurable_const.mul h.test.2.2⟩
    exact h.test.2.1.mono fun _ hx => mul_nonneg hc hx
  intro S H u hS hH hu hh
  have he : value ν₀ (H * c • X) = c * value ν₀ (H*X) := by
    unfold value
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun _ => mul_left_comm ..)
  rw [he,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.apply hS hH hu hh) hc

theorem Bound.zero : Bound P₀ ν₀ U 0 0 := by
  have h : Bound P₀ ν₀ U 1 1 := .residue (.unit U)
  simpa only [zero_smul,zero_mul] using h.scale (c := 0) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
