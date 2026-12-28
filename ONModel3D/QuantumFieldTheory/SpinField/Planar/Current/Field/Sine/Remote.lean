module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Comparison

/-! Inverse decay of the weighted sum of the two transverse rows
outside the calibration box. A single axial measurement of each charge
suffices, so no decay assumption on the field-dependent kernels enters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open NonGaussian Threshold StatisticalMechanics
open StatisticalMechanics.Susceptibility hiding boxSum
open PhaseDiagram.Decay.Product.Axis (IsReading)
open PhaseDiagram.Decay (axis)
open Stiffness.Slab (fieldKernel)
open Charge.Tail (radius radius_le)

variable {h b : ℝ} {s : ℕ}

theorem radius_coord (x : Site) : ∃ i, (x i).natAbs = radius x := by
  obtain ⟨i,hi⟩ := PhaseDiagram.Decay.Radial.exists_rad x
  refine ⟨i,hi.trans (le_antisymm ?_ ?_)⟩
  · exact PhaseDiagram.Decay.Radial.mem_box_iff.mp (radius_le.mp le_rfl)
  · exact radius_le.mpr (PhaseDiagram.Decay.Radial.mem_box_iff.mpr le_rfl)

/-- A common absolute constant works for all fields and calibration scales. -/
theorem exterior_profile :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → ∀ s : ℕ, 1 ≤ s → ∀ D : ℝ, 0 < D →
      sine h (axis s) ≤ D * harmonic h ^ 2 →
      fieldKernel (N := 2) betaChi 0 1 h (axis s) ≤ D * magnet h ^ 2 →
      ∀ x ∉ box s, profile h x ≤ (C * D) * harmonic h ^ 2 * s / (1 + radius x : ℝ) := by
  obtain ⟨C,hC,hd⟩ := IsReading.ratio
  refine ⟨6*C,by positivity,fun h hh s hs D hD hL hK x hx => ?_⟩
  let r := radius x
  have hr : s ≤ r := le_of_not_ge (mt radius_le.mp hx)
  have hp : (1:ℝ) ≤ r := by exact_mod_cast hs.trans hr
  have hr' := zero_lt_one.trans_le hp
  obtain ⟨i,hi⟩ := radius_coord x
  have hu := harmonic_pos hh
  have hm := magnet_pos hh
  let E := C * ((s:ℝ)/r) * D
  have he : 0 ≤ E := by unfold E; positivity
  have h₁ : sine h (axis r) ≤ E * harmonic h ^ 2 := by
    rw [show E = C * ((s:ℝ)/r) * D from rfl,mul_assoc]
    exact (hd (sine_reading hh) s r hs hr).trans (mul_le_mul_of_nonneg_left hL (by positivity))
  have h₂ : fieldKernel (N := 2) betaChi 0 1 h (axis r) ≤ E * magnet h ^ 2 := by
    rw [show E = C * ((s:ℝ)/r) * D from rfl,mul_assoc]
    exact (hd (Kernel.reading (N := 2) (i := 0) (j := 1) (by decide) (by decide)
      betaChi_pos hh) s r hs hr).trans (mul_le_mul_of_nonneg_left hK (by positivity))
  have h₃ : mixed h x ≤ E * harmonic h * magnet h := by
    apply le_of_sq_le_sq _ (by positivity)
    have ht := mixed_square hh x i
    rw [hi] at ht
    have hk := Kernel.nonneg (N := 2) (i := 0) (j := 1)
      (by decide) (by decide) betaChi_pos hh (axis r)
    exact ht.trans ((mul_le_mul h₁ h₂ hk (by positivity)).trans_eq (by ring))
  have h₄ : sine h x ≤ E * harmonic h ^ 2 := by
    have ht := (sine_reading hh).le_coord x i
    rw [hi] at ht
    exact ht.trans h₁
  have h₅ : profile h x ≤ 3 * E * harmonic h ^ 2 := by
    refine (add_le_add h₄ (mul_le_mul_of_nonneg_left h₃
      (by positivity : 0 ≤ 2 * harmonic h / magnet h))).trans_eq ?_
    field_simp
    ring
  refine h₅.trans ?_
  change 3 * E * harmonic h ^ 2 ≤ 6*C*D * harmonic h ^ 2 * s / (1 + r : ℝ)
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (by linarith only [hp] : (1:ℝ)+r ≤ 2*r)
    (by positivity)).trans_eq ?_
  unfold E
  field_simp
  norm_num

/-- The ordinary axis requires no growth hypothesis. -/
theorem ordinary_axis {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (hs : 1 ≤ s) (hb : 0 < b)
    (hm : b * Real.sqrt (boxDensity ν s) ≤ magnet h) :
    fieldKernel (N := 2) betaChi 0 1 h (axis s) ≤
      (Critical.pointDecayConstant / b^2) * magnet h ^ 2 := by
  have hu := boxDensity_pos hν hs
  have hg := axial_upper hν hs
  rw [mul_div_assoc] at hg
  change axial ν s ≤ Critical.pointDecayConstant * boxDensity ν s at hg
  have ht := pow_le_pow_left₀ (by positivity) hm 2
  rw [mul_pow,Real.sq_sqrt hu.le] at ht
  refine (kernel_le_free hν hh _).trans ?_
  change axial ν s / 2 ≤ _
  refine le_trans (b := Critical.pointDecayConstant * boxDensity ν s)
    (by linarith only [hg,axial_nonneg hν s]) ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact le_trans (by exact le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ht
    Critical.pointDecayConstant_pos.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
