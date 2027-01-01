module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Reading

/-! A bounded comparison field and a second moment error control the exceptional mass of a conditional prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow

open MeasureTheory Filter Meet.Marker
open scoped Classical

theorem measured {Ω : Type} {Y : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Z H : Ω → ℝ} {B E : ℝ}
    (hm : Y ≤ mΩ) (hX : Integrable X μ)
    (hH : H =ᵐ[μ] μ[X | Y]) (hZ : ∀ᵐ x ∂μ, |Z x| ≤ B)
    (he : Second μ (X-Z) E) :
    (∫ x, if B + 1 < |H x| then (1:ℝ) else 0 ∂μ) ≤ E^2 := by
  have hz : Integrable Z μ := by
    have ht := hX.sub (he.1.integrable one_le_two)
    rwa [sub_sub_cancel] at ht
  have hb : ∀ᵐ x ∂μ, |μ[Z|Y] x| ≤ B := ae_bdd_abs_condExp_of_ae_bdd_abs hZ
  refine le_trans (b := ∫ x, μ[(X-Z)^2 | Y] x ∂μ) ?_ ?_
  · refine integral_mono_of_nonneg (.of_forall fun x => by change 0 ≤ if B + 1 < |H x| then (1 : ℝ) else 0; split <;> simp)
      integrable_condExp ?_
    filter_upwards [hH,hb,condExp_sub hX hz Y,square hm he.1] with x hx hu ht hw
    rw [ht,Pi.sub_apply,← hx] at hw
    change (if B + 1 < |H x| then (1 : ℝ) else 0) ≤ _
    split
    · rename_i h
      have hk := abs_sub_abs_le_abs_sub (H x) (μ[Z|Y] x)
      have hh : 1 ≤ |H x - μ[Z|Y] x| := by linarith only [h,hu,hk]
      exact (one_le_pow₀ hh (n := 2)).trans (by rwa [sq_abs])
    exact (sq_nonneg _).trans hw
  rw [integral_condExp hm]
  exact he.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow
end
