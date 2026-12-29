module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Multiply

/-! Bounded real plane readings act by multiplication on the complex
time-zero space. The vacuum yields the reading itself. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet

open Critical Filter MeasureTheory
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Plane.Embedding (realVector)

variable (μ : FieldLaw 2) (H : Field 2 → ℝ)
    (hH : Measurable[zeroRecord] H) (hb : ∀ ω, |H ω| ≤ 1)

private theorem mul_preserves_record (X : space μ) :
    mul μ.toMeasure H (hH.mono zeroRecord_le le_rfl) hb X.val ∈ planeSpace μ := by
  have hC : Measurable[zeroRecord] (fun ω => (H ω : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hH
  have hX := mem_lpMeas_iff_aestronglyMeasurable.mp X.property
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((hC.stronglyMeasurable.aestronglyMeasurable.mul hX).congr
      (mul_ae μ.toMeasure H (hH.mono zeroRecord_le le_rfl) hb X.val).symm)

/-- Multiplication on the closed space of complex zero-plane readings. -/
def multiplier : space μ →L[ℂ] space μ :=
  ((mul μ.toMeasure H (hH.mono zeroRecord_le le_rfl) hb).comp (planeSpace μ).subtypeL).codRestrict
    (planeSpace μ) (mul_preserves_record μ H hH hb)

theorem multiplier_apply (X : space μ) :
    (multiplier μ H hH hb X).val =
      mul μ.toMeasure H (hH.mono zeroRecord_le le_rfl) hb X.val := by
  unfold multiplier
  rfl

private theorem realVector_ae (h : Lp ℝ 2 μ.toMeasure)
    (hh : h ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure) :
    ⇑(realVector h hh).val =ᵐ[μ.toMeasure] fun ω => (h ω : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp' h

theorem multiplier_vacuum (h : Lp ℝ 2 μ.toMeasure)
    (hh : h ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure) (he : ⇑h =ᵐ[μ.toMeasure] H) :
    multiplier μ H hH hb (vacuum μ) = realVector h hh := by
  apply Subtype.ext
  rw [multiplier_apply]
  apply Lp.ext
  filter_upwards [mul_ae μ.toMeasure H (hH.mono zeroRecord_le le_rfl) hb (vacuum μ).val,
    vacuum_ae μ,realVector_ae μ h hh,he] with ω hm hv hr hω
  rw [hm,hv,mul_one,hr,hω]

theorem multiplier_square (h H₂ : Lp ℝ 2 μ.toMeasure)
    (hh : h ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hh₂ : H₂ ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (he : ⇑h =ᵐ[μ.toMeasure] H) (hs : ⇑H₂ =ᵐ[μ.toMeasure] fun ω => (h ω)^2) :
    multiplier μ H hH hb (realVector h hh) = realVector H₂ hh₂ := by
  apply Subtype.ext
  rw [multiplier_apply]
  apply Lp.ext
  filter_upwards [mul_ae μ.toMeasure H (hH.mono zeroRecord_le le_rfl) hb (realVector h hh).val,
    realVector_ae μ h hh,realVector_ae μ H₂ hh₂,he,hs] with ω hm hr hr₂ hω hω₂
  rw [hm,hr,hr₂,hω₂,← hω,Complex.ofReal_pow,pow_two]

/-- Replace an almost everywhere bounded plane reading by a pointwise
bounded measurable representative in the same record. -/
theorem exists_bounded_representative (h : Lp ℝ 2 μ.toMeasure)
    (hh : h ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |h ω| ≤ 1) :
    ∃ H : Field 2 → ℝ, Measurable[zeroRecord] H ∧ (∀ ω, |H ω| ≤ 1) ∧
      ⇑h =ᵐ[μ.toMeasure] H := by
  have hr := mem_lpMeas_iff_aestronglyMeasurable.mp hh
  let g := hr.mk h
  let H (ω : Field 2) := max (-1) (min 1 (g ω))
  have hg : Measurable[zeroRecord] g := hr.measurable_mk
  have hH : Measurable[zeroRecord] H := by
    let _ : MeasurableSpace (Field 2) := zeroRecord
    exact measurable_const.max (measurable_const.min hg)
  refine ⟨H,hH,fun ω => abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩,?_⟩
  filter_upwards [hr.ae_eq_mk,hb] with ω he hw
  change h ω = g ω at he
  change h ω = max (-1) (min 1 (g ω))
  rw [← he,min_eq_right (abs_le.mp hw).2,max_eq_right (abs_le.mp hw).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet
end
