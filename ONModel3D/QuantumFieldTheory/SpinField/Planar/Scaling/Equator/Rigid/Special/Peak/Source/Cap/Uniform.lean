module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Exhaustion
import Mathlib.Tactic.Positivity

/-! Uniform removal of the two caps in the seminorm controlling
the two-point variation. The bound is independent of the amount of
antipodal smoothing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

def oscillation (z : Point 2) (f : Point 2 → ℝ) (q : Point 2) :=
  singular (chord 0 q) * |f q| + singular (chord z q) * |f q - f z|

def cost (z : Point 2) (f : Point 2 → ℝ) :=
  |f z| + ∫ q, oscillation z f q ∂area

theorem oscillation_nonneg (z : Point 2) (f : Point 2 → ℝ) (q : Point 2) :
    0 ≤ oscillation z f q :=
  add_nonneg (mul_nonneg (singular_nonneg _ _) (abs_nonneg _))
    (mul_nonneg (singular_nonneg _ _) (abs_nonneg _))

theorem cost_nonneg (z : Point 2) (f : Point 2 → ℝ) : 0 ≤ cost z f :=
  add_nonneg (abs_nonneg _) (integral_nonneg (oscillation_nonneg z f))

theorem oscillation_measurable {f : Point 2 → ℝ} (hf : Measurable f) (z : Point 2) :
    Measurable (oscillation z f) :=
  (((measurable_pole 0).pow_const (-(13 / 8) : ℝ)).mul hf.abs).add
    (((measurable_pole z).pow_const (-(13 / 8) : ℝ)).mul (hf.sub_const (f z)).abs)

private theorem pair_bound :
    ∃ f : Point 2 × Point 2 → ℝ, Integrable f (area.prod area) ∧
      ∀ n : ℝ, ∀ ρ > 0, ∀ z ≠ 0, ∀ᵐ q ∂area,
        oscillation z (omitted n ρ z) q ≤ (missedPair n).indicator f (z, q) := by
  obtain ⟨C, _, hC⟩ := second_estimate
  refine ⟨fun a => 8 * firstBound a.1 a.2 + C * secondBound a.1 a.2,
    (first_integrable.const_mul _).add (second_integrable.const_mul _), ?_⟩
  intro n ρ hρ z hz
  filter_upwards [area.ae_ne 0, chord_range z] with q hq h
  by_cases hp : (z, q) ∈ missedPair n
  · rw [Set.indicator_of_mem hp]
    exact add_le_add (first_estimate n hρ.le hq h.2) (hC n ρ hρ.le z hz q hq h)
  have he : window n z = 1 ∧ window n q = 1 := by simpa [missedPair, missing] using hp
  rw [Set.indicator_of_notMem hp]
  simp only [oscillation, omitted, he.1, he.2, sub_self, zero_mul, abs_zero,
    mul_zero, add_zero, le_refl]

private theorem point_bound (n : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (z : Point 2) :
    |omitted n ρ z z| ≤ (missing n).indicator
      (fun q => 4 * (1 + oppositeCost (chord 0 q))) z := by
  by_cases h : z ∈ missing n
  · rw [Set.indicator_of_mem h]
    exact omitted_size n hρ z
  have he : window n z = 1 := not_not.mp h
  rw [Set.indicator_of_notMem h, omitted, he, sub_self, zero_mul, abs_zero]

theorem uniform_cost :
    ∃ H : ℝ → Point 2 → ℝ, (∀ n, Integrable (H n) area) ∧
      Tendsto (fun n => ∫ z, H n z ∂area) atTop (𝓝 0) ∧
      ∀ n : ℝ, ∀ ρ > 0, ∀ᵐ z ∂area,
        Integrable (oscillation z (omitted n ρ z)) area ∧ cost z (omitted n ρ z) ≤ H n z := by
  obtain ⟨f, hf, ha⟩ := pair_bound
  let g (q : Point 2) := 4 * (1 + oppositeCost (chord 0 q))
  have hg : Integrable g area := ((integrable_const 1).add opposite_integrable).const_mul 4
  have h₁ (n : ℝ) := hg.indicator (measurable_missing n)
  have h₂ (n : ℝ) := hf.indicator (measurable_pair n)
  refine ⟨fun n z => (missing n).indicator g z + ∫ q, (missedPair n).indicator f (z, q) ∂area,
    fun n => (h₁ n).add (h₂ n).integral_prod_left, ?_, ?_⟩
  · have ht := (missing_limit hg).add (pair_limit hf)
    rw [zero_add] at ht
    exact ht.congr fun n => (integral_add (h₁ n) (h₂ n).integral_prod_left).symm
  · intro n ρ hρ
    filter_upwards [area.ae_ne 0, (h₂ n).prod_right_ae] with z hz hi
    have hm : Measurable (omitted n ρ z) :=
      (measurable_const.sub (window_smooth n).continuous.measurable).mul
        (direction_smooth hρ z).continuous.measurable
    have he := ha n ρ hρ z hz
    have hc := hi.mono' (oscillation_measurable hm z).aestronglyMeasurable (by
      filter_upwards [he] with q hq
      rwa [Real.norm_of_nonneg (oscillation_nonneg _ _ _)])
    exact ⟨hc, add_le_add (point_bound n hρ.le z) (integral_mono_ae hc hi he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
