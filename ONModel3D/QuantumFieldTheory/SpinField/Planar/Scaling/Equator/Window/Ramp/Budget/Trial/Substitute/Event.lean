module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Tail
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An exceptional input can depend on fresh private randomness. A truncation
at the tangent to the square-root bound transfers the budget from field events
to events of the complete experiment without increasing its constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics
open scoped Real

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : Ω → Ξ} {g : Ξ → ℝ} {C : ℝ}

private theorem tangent {p q : ℝ} (hc : 0 ≤ C) (hp : 0 < p) (hq : 0 ≤ q) :
    p * (C / (2 * √p)) + (C * √q - q * (C / (2 * √p))) ≤ C * √p := by
  have h := mul_nonneg hc (sq_nonneg (√p - √q))
  rw [sub_sq, Real.sq_sqrt hp.le, Real.sq_sqrt hq] at h
  have hs := Real.sqrt_pos.mpr hp
  field_simp
  rw [Real.sq_sqrt hp.le]
  linarith only [h]

/-- The event estimate holds after any extension of the field law.
There is no independence requirement on the exceptional event. -/
theorem event (hf : MeasurePreserving f μ ν) (hm : Measurable g) (hi : Integrable g ν)
    (hc : 0 ≤ C) (h : ∀ A : Set Ξ, (∫ x in A, g x ∂ν) ≤ C * √(ν.real A))
    (E : Set Ω) : (∫ x in E, g (f x) ∂μ) ≤ C * √(μ.real E) := by
  rcases (measureReal_nonneg (μ := μ) (s := E)).eq_or_lt with he|he
  · have hz := (measureReal_eq_zero_iff (measure_ne_top μ E)).mp he.symm
    simp [hz, measureReal_def]
  let t := C / (2 * √(μ.real E))
  let A := {y | t < g y}
  let u := fun y => max (g y - t) 0
  have ha : MeasurableSet A := measurableSet_lt measurable_const hm
  have hu : Integrable u ν := (hi.sub (integrable_const t)).sup (integrable_const 0)
  have hv : Integrable (fun x => u (f x)) μ := hf.integrable_comp_of_integrable hu
  have hr : (∫ x, u (f x) ∂μ) = (∫ y in A, g y ∂ν) - ν.real A * t := by
    have eq : u = A.indicator (fun y => g y - t) := by
      funext y
      by_cases hy : t < g y
      · exact (max_eq_left (sub_nonneg.mpr hy.le)).trans (Set.indicator_of_mem (show y ∈ A from hy) (fun y => g y - t)).symm
      exact (max_eq_right (sub_nonpos.mpr (le_of_not_gt hy))).trans
        (Set.indicator_of_notMem (show y ∉ A from hy) (fun y => g y - t)).symm
    have hmap : (∫ x, u (f x) ∂μ) = ∫ y, u y ∂ν := by
      rw [← hf.map_eq] at hu ⊢
      exact (integral_map hf.measurable.aemeasurable hu.aestronglyMeasurable).symm
    rw [hmap, eq, integral_indicator ha, integral_sub hi.restrict (integrable_const _),
      setIntegral_const, smul_eq_mul]
  calc
    _ ≤ ∫ x in E, t + u (f x) ∂μ := by
      apply integral_mono (hf.integrable_comp_of_integrable hi).restrict
        ((integrable_const _).add hv.restrict)
      intro x
      exact sub_le_iff_le_add'.mp (le_max_left _ _)
    _ ≤ μ.real E * t + (∫ x, u (f x) ∂μ) := by
      rw [integral_add (integrable_const _) hv.restrict, setIntegral_const, smul_eq_mul]
      exact add_le_add_right (setIntegral_le_integral hv (ae_of_all _ fun _ => le_max_right _ _)) _
    _ ≤ μ.real E * t + (C * √(ν.real A) - ν.real A * t) := by
      rw [hr]
      exact add_le_add_right (sub_le_sub (h A) le_rfl) _
    _ ≤ _ := tangent hc he measureReal_nonneg

/-- The exact density from the true windows pays the exceptional branch
even when the event also tests the noisy answers. -/
theorem increment_event {ρ : ProbabilityMeasure (SpinConfiguration 2)}
    {J P U : Finset Site} {σ : Ω → SpinConfiguration 2}
    (hs : MeasurePreserving σ μ ρ.toMeasure) (hc : 0 ≤ C)
    (h : ∀ A : Set (SpinConfiguration 2), (∫ x in A, max (increment ρ J P U x) 0
        ∂ρ.toMeasure) ≤ C * √(ρ.toMeasure.real A)) (E : Set Ω) :
    (∫ x in E, increment ρ J P U (σ x) ∂μ) ≤ C * √(μ.real E) := by
  have hi : Integrable (increment ρ J P U) ρ.toMeasure :=
    (info_int ρ (J ∪ P) U).sub (info_int ρ J U)
  have hm (V : Finset Site) : Measurable (info ρ V U) :=
    (((continuous_actual ρ (V ∪ U)).measurable.log).sub
      (continuous_actual ρ V).measurable.log).sub (continuous_actual ρ U).measurable.log
  have hu := hi.sup (integrable_const (0 : ℝ))
  apply le_trans _ (event hs (((hm _).sub (hm _)).max measurable_const) hu hc h E)
  exact integral_mono (hs.integrable_comp_of_integrable hi).restrict
    (hs.integrable_comp_of_integrable hu).restrict fun _ => le_max_left _ _

/-- An explicit power bound on the information needed to reveal the flag. -/
theorem binary {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) : Real.binEntropy p ≤ 3 * √p := by
  rcases hp.eq_or_lt with h|h
  · simp [← h]
  rcases hu.eq_or_lt with h'|h'
  · simp [h']
  have hq := sub_pos.mpr h'
  have hb := Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr h))
  rw [Real.log_inv, Real.log_sqrt hp] at hb
  have hi := mul_le_mul_of_nonneg_left hb hp
  have hs : p * (√p)⁻¹ = √p := by
    rw [mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr h).ne', ← sq, Real.sq_sqrt hp]
  rw [mul_sub, hs] at hi
  have hk := Real.self_sub_one_le_mul_log hq.le
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  linarith only [hi, hk, hp, Real.sqrt_nonneg p]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
