module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.L2Space

/-! Squared errors of conditional expectations on a coupling are controlled by the original errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Extension

open MeasureTheory Filter
open scoped Topology

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
  {ρ : Measure Ξ} {μ : Measure Ω} {s : Ξ → Ω} {X Y : Ω → ℝ}

theorem transport (hs : MeasurePreserving s ρ μ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ ξ, (X (s ξ) - Y (s ξ)) ^ 2 ∂ρ) = ∫ ω, (X ω - Y ω) ^ 2 ∂μ := by
  have hi := (hX.sub hY).integrable_sq
  rw [← hs.map_eq] at hi ⊢
  exact (integral_map hs.measurable.aemeasurable hi.aestronglyMeasurable).symm

variable [IsFiniteMeasure μ]

theorem contraction (m : MeasurableSpace Ω) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ ω, ((μ[X | m]) ω - (μ[Y | m]) ω) ^ 2 ∂μ) ≤
      ∫ ω, (X ω - Y ω) ^ 2 ∂μ := by
  have hi : Integrable (fun ω => ‖(X - Y) ω‖ ^ (2 : ℝ)) μ := by
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using (hX.sub hY).integrable_sq
  have hb := integral_norm_condExp_rpow_le (m := m) (f := X - Y) one_le_two hi
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Pi.sub_apply] at hb
  refine Eq.trans_le (integral_congr_ae ?_) hb
  filter_upwards [condExp_sub (hX.integrable one_le_two) (hY.integrable one_le_two) m]
    with ω hω
  rw [hω, Pi.sub_apply]

theorem transfer (hs : MeasurePreserving s ρ μ) (m : MeasurableSpace Ω)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ ξ, ((μ[X | m]) (s ξ) - (μ[Y | m]) (s ξ)) ^ 2 ∂ρ) ≤
      ∫ ξ, (X (s ξ) - Y (s ξ)) ^ 2 ∂ρ := by
  let _ : MeasurableSpace Ω := mΩ
  exact (transport hs (hX.condExp (m := m) one_le_two) (hY.condExp (m := m) one_le_two)).trans_le
    ((contraction m hX hY).trans_eq (transport hs hX hY).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Extension
end
