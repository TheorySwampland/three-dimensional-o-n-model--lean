module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From the square-root affinity of two normalized densities to total
variation and bounded readings, ising-ii/prism/bridge.md, lines 19–38. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open MeasureTheory

private theorem variation_scalar (a b t : ℝ) :
    0 ≤ (16 + 2 * t^2) * (a^2 + b^2) - 32 * (a * b) - 8 * t * |a^2 - b^2| := by
  rcases le_total (b^2) (a^2) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (add_nonneg (sq_nonneg (4 * (a - b) - t * (a + b)))
      (sq_nonneg (t * (a - b)))).trans_eq (by ring)
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    exact (add_nonneg (sq_nonneg (4 * (b - a) - t * (a + b)))
      (sq_nonneg (t * (a - b)))).trans_eq (by ring)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace (X × X)] (Q : Measure (X × X)) [IsFiniteMeasure Q]
    (r : C(X, ℝ)) (hr : ∀ x, 0 < r x)
    (h₁ : (∫ z, r z.1 ∂Q) = 1) (h₂ : (∫ z, r z.2 ∂Q) = 1)

include hr h₁ h₂

theorem variation_sq_le :
    (∫ z, |r z.1 - r z.2| ∂Q)^2 ≤
      8 * (1 - ∫ z, Real.sqrt (r z.1) * Real.sqrt (r z.2) ∂Q) := by
  let t := ∫ z, |r z.1 - r z.2| ∂Q
  have ha : Continuous (fun z : X × X => r z.1) := r.continuous.comp continuous_fst
  have hb : Continuous (fun z : X × X => r z.2) := r.continuous.comp continuous_snd
  have hi {f : X × X → ℝ} (hf : Continuous f) : Integrable f Q :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp : 0 ≤ ∫ z, (16 + 2 * t^2) * (r z.1 + r z.2) -
      32 * (Real.sqrt (r z.1) * Real.sqrt (r z.2)) - 8 * t * |r z.1 - r z.2| ∂Q := by
    refine integral_nonneg fun z => ?_
    change (0 : ℝ) ≤ _
    simpa only [Real.sq_sqrt (hr _).le] using
      variation_scalar (Real.sqrt (r z.1)) (Real.sqrt (r z.2)) t
  have ha' : Integrable (fun z => (16 + 2 * t^2) * (r z.1 + r z.2)) Q :=
    (hi (ha.add hb)).const_mul _
  have hb' : Integrable (fun z => 32 * (Real.sqrt (r z.1) * Real.sqrt (r z.2))) Q :=
    (hi (ha.sqrt.mul hb.sqrt)).const_mul _
  have hc' : Integrable (fun z => 8 * t * |r z.1 - r z.2|) Q :=
    (hi (ha.sub hb).abs).const_mul _
  rw [integral_sub (by exact ha'.sub hb') hc', integral_sub ha' hb',
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add (hi ha) (hi hb), h₁, h₂] at hp
  unfold t at hp
  linarith only [hp]

theorem test_variation_sq_le (F : C(X × X, ℝ)) (M : ℝ) (hM : ∀ z, |F z| ≤ M) :
    ((∫ z, F z * r z.1 ∂Q) - (∫ z, F z * r z.2 ∂Q))^2 ≤
      8 * M^2 * (1 - ∫ z, Real.sqrt (r z.1) * Real.sqrt (r z.2) ∂Q) := by
  have ha : Continuous (fun z : X × X => r z.1) := r.continuous.comp continuous_fst
  have hb : Continuous (fun z : X × X => r z.2) := r.continuous.comp continuous_snd
  have hi {f : X × X → ℝ} (hf : Continuous f) : Integrable f Q :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h : |(∫ z, F z * r z.1 ∂Q) - (∫ z, F z * r z.2 ∂Q)| ≤
      M * ∫ z, |r z.1 - r z.2| ∂Q := by
    have hfa : Integrable (fun z => F z * r z.1) Q := hi (F.continuous.mul ha)
    have hfb : Integrable (fun z => F z * r z.2) Q := hi (F.continuous.mul hb)
    rw [← integral_sub hfa hfb, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => abs_nonneg _) ((hi (ha.sub hb).abs).const_mul M) ?_)
    filter_upwards with z
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM z) (abs_nonneg _)
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left (variation_sq_le Q r hr h₁ h₂) (sq_nonneg M)).trans_eq
    (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
