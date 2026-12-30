module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Test.Oracle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Quantize

/-! For a finite report, average each test separately on the
corresponding cell. Empty cells receive a fixed probability law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open scoped Classical Topology

namespace Compress

variable {Ω S : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] {b : Ω → S}
    {F : S → Ω → ℝ}

def draw (ν μ : Measure Ω) (E : Set Ω) :=
  if ν E = 0 then μ else (ν E)⁻¹ • ν.restrict E

instance [IsFiniteMeasure ν] [IsProbabilityMeasure μ] (E : Set Ω) :
    IsProbabilityMeasure (draw ν μ E) := by
  constructor
  by_cases h : ν E = 0
  · simp [draw,h]
  rw [draw,ite_eq_right h,smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)

theorem draw_mass [IsFiniteMeasure ν] (μ : Measure Ω) (E : Set Ω) (H : Ω → ℝ) :
    (∫ x in E, H x ∂ν) = ν.real E * ∫ x, H x ∂draw ν μ E := by
  by_cases h : ν E = 0
  · rw [Measure.restrict_eq_zero.mpr h,integral_zero_measure,measureReal_def,h,
      ENNReal.toReal_zero,zero_mul]
  have h' := (ENNReal.toReal_pos h (measure_ne_top ν E)).ne'
  rw [draw,ite_eq_right h,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    measureReal_def,← mul_assoc,mul_inv_cancel₀ h',one_mul]

theorem integral_bins (hb : Measurable b) (hf : ∀ s, Integrable (F s) μ) :
    (∫ x, F (b x) x ∂μ) = ∑ s, ∫ x in b ⁻¹' {s}, F s x ∂μ := by
  have h (x) : F (b x) x = ∑ s, (b ⁻¹' {s}).indicator (F s) x := by
    symm
    rw [Finset.sum_eq_single (b x)]
    · simp
    · intro s _ hs
      simp [Ne.symm hs]
    · simp
  simp_rw [h]
  rw [integral_finsetSum _ fun s _ => (hf s).indicator (hb (measurableSet_singleton s))]
  exact Finset.sum_congr rfl fun s _ => integral_indicator (hb (measurableSet_singleton s))

theorem integral_key [IsFiniteMeasure μ] (hb : Measurable b) (u : S → ℝ) :
    (∫ x, u (b x) ∂μ) = ∑ s, μ.real (b ⁻¹' {s}) * u s := by
  have h := integral_bins (μ := μ) (F := fun s _ => u s) hb fun _ => integrable_const _
  simpa only [integral_const,smul_eq_mul,measureReal_restrict_apply_univ] using h

theorem total [IsProbabilityMeasure μ] (hb : Measurable b) :
    ∑ s, μ.real (b ⁻¹' {s}) = 1 := by
  simpa only [integral_const,probReal_univ,one_smul,mul_one] using
    (integral_key (μ := μ) hb (fun _ => 1)).symm

theorem cell_center [IsFiniteMeasure ν] (μ : Measure Ω) (hb : Measurable b)
    (hf : ∀ s, Integrable (F s) ν) (w : S → ℝ) :
    (∫ x, w (b x) * (F (b x) x - ∫ y, F (b x) y ∂draw ν μ (b ⁻¹' {b x})) ∂ν) = 0 := by
  let m s := ∫ y, F s y ∂draw ν μ (b ⁻¹' {s})
  let G s x := w s * (F s x - m s)
  have hg (s) : Integrable (G s) ν :=
    ((hf s).sub (integrable_const _)).const_mul _
  change (∫ x, G (b x) x ∂ν) = 0
  rw [integral_bins (F := G) hb hg]
  refine Finset.sum_eq_zero fun s _ => ?_
  unfold G
  rw [integral_const_mul,integral_sub (hf s).integrableOn (integrable_const _),
    integral_const,smul_eq_mul,measureReal_restrict_apply_univ,draw_mass μ]
  exact mul_eq_zero_of_right _ (sub_self _)

end Compress

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
