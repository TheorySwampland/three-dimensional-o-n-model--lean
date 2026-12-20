module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Tactic.Linarith

/-! The square-root bound by the one-step entropy difference in
prism/bridge.md, lines 19–36. Only the constant function and the
logarithm of the second density are needed in the testing identity. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open MeasureTheory

theorem sqrt_sub_sq_le_entropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt a - Real.sqrt b)^2 ≤ a * Real.log a - a * Real.log b - a + b := by
  have hsa := Real.sqrt_pos.mpr ha
  have hsb := Real.sqrt_pos.mpr hb
  have h := Real.log_le_sub_one_of_pos (div_pos hsb hsa)
  rw [Real.log_div hsb.ne' hsa.ne', Real.log_sqrt hb.le, Real.log_sqrt ha.le,
    le_sub_iff_add_le, le_div_iff₀ hsa] at h
  have hm := mul_le_mul_of_nonneg_right h hsa.le
  rw [mul_assoc, ← sq, Real.sq_sqrt ha.le] at hm
  linarith only [hm, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    (Q : Measure (X × X)) [IsFiniteMeasure Q]

private theorem integrable_pair {F : X × X → ℝ} (hc : Continuous F) (hm : Measurable F) :
    Integrable F Q := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => hC z (Set.mem_univ z))

theorem integral_sqrt_sub_sq_le_entropy [OpensMeasurableSpace X] {r s : C(X, ℝ)}
    (hr : ∀ x, 0 < r x) (hs : ∀ x, 0 < s x)
    (h : ∀ G : C(X, ℝ), (∫ z, r z.1 * G z.2 ∂Q) = ∫ z, s z.2 * G z.2 ∂Q) :
    (∫ z, (Real.sqrt (r z.1) - Real.sqrt (s z.2))^2 ∂Q) ≤
      (∫ z, r z.1 * Real.log (r z.1) ∂Q) - ∫ z, s z.2 * Real.log (s z.2) ∂Q := by
  have hlr : Continuous (fun x => Real.log (r x)) := r.continuous.log fun x => (hr x).ne'
  have hls : Continuous (fun x => Real.log (s x)) := s.continuous.log fun x => (hs x).ne'
  have hir : Integrable (fun z : X × X => r z.1) Q :=
    integrable_pair Q (r.continuous.comp continuous_fst) (r.continuous.measurable.comp measurable_fst)
  have his : Integrable (fun z : X × X => s z.2) Q :=
    integrable_pair Q (s.continuous.comp continuous_snd) (s.continuous.measurable.comp measurable_snd)
  have hrr : Integrable (fun z : X × X => r z.1 * Real.log (r z.1)) Q :=
    integrable_pair Q ((r.continuous.mul hlr).comp continuous_fst)
      ((r.continuous.mul hlr).measurable.comp measurable_fst)
  have hrs : Integrable (fun z : X × X => r z.1 * Real.log (s z.2)) Q :=
    integrable_pair Q ((r.continuous.comp continuous_fst).mul (hls.comp continuous_snd))
      ((r.continuous.measurable.comp measurable_fst).mul (hls.measurable.comp measurable_snd))
  have h₁ : (∫ z, r z.1 ∂Q) = ∫ z, s z.2 ∂Q := by
    simpa only [ContinuousMap.one_apply, mul_one] using h 1
  have h₂ : (∫ z, r z.1 * Real.log (s z.2) ∂Q) = ∫ z, s z.2 * Real.log (s z.2) ∂Q :=
    h ⟨_, hls⟩
  calc
    _ ≤ ∫ z, r z.1 * Real.log (r z.1) - r z.1 * Real.log (s z.2) - r z.1 + s z.2 ∂Q :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (((hrr.sub hrs).sub hir).add his)
        (ae_of_all _ fun z => sqrt_sub_sq_le_entropy (hr z.1) (hs z.2))
    _ = _ := by
      rw [integral_add ((hrr.sub' hrs).sub' hir) his, integral_sub (hrr.sub' hrs) hir,
        integral_sub hrr hrs, h₂, h₁, sub_add_cancel]

end QFTModel.ONModel3D.StatisticalMechanics.Prism
