module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Tail.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Ring
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Disintegrate a bounded remote test without a pointwise
bound on an arbitrary representative of its equivalence class. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open MeasureTheory ProbabilityTheory Filter
open Stress.Fixed.Gap.Report (Test error)
open Recovery.Tail (predict covariance)
open scoped Classical ProbabilityTheory

variable {Ω U V Y : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    [mV : MeasurableSpace V] [mY : MeasurableSpace Y]
    [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {B δ : ℝ}
    {x : Ω → U} {z : Ω → V} {R : Ω → Y} {f : U → ℝ} {W : Ω → ℝ}

omit [StandardBorelSpace V] [Nonempty V] [IsProbabilityMeasure μ] in
theorem remote_test (hB : 0 ≤ B) (hw : Measurable[mV.comap z] W)
    (hb : ∀ᵐ a ∂μ, |W a| ≤ B) :
    ∃ g : V → ℝ, Test g 1 ∧ ∀ᵐ a ∂μ, W a = g (z a)*B := by
  obtain ⟨G,hG,rfl⟩ := hw.exists_eq_measurable_comp
  let g := fun a => max (-1:ℝ) (min 1 (G a / B))
  refine ⟨g,⟨measurable_const.max (measurable_const.min (hG.div_const _)),fun a =>
    abs_le.mpr ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩⟩,?_⟩
  filter_upwards [hb] with a ha
  change |G (z a)| ≤ B at ha
  change G (z a) = g (z a)*B
  rcases hB.eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact abs_nonpos_iff.mp (ha.trans h.ge)
  have hh : |G (z a) / B| ≤ 1 := by
    rw [abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]
    exact ha
  have hx := abs_le.mp hh
  rw [show g (z a) = G (z a) / B from (congrArg (max (-1:ℝ))
    (min_eq_right hx.2)).trans (max_eq_right hx.1),div_mul_cancel₀ _ h.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
