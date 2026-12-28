module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Angular

/-! Uniform bounds on the angular table and its angular derivative
on bounded sets of times and logarithmic apertures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

variable {Ω : Type*} [MeasurableSpace Ω] {M : ℝ → ℝ → ℝ → ℝ} {B R p : ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {x y : Ω → ℝ}

namespace Label

theorem raw_bound (h : Label M B μ x y R) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ T → ∀ b ∈ Ioc 0 B,
      |raw M μ x y t b| ≤ C * (1 + |Real.log b|) := by
  obtain ⟨r, hr⟩ := h.support.exists
  obtain ⟨C, hc, he⟩ := h.bound (T + R) (add_nonneg hT ((abs_nonneg _).trans hr.1))
  refine ⟨C, hc, fun t ht b hb => ?_⟩
  rw [raw, ← Real.norm_eq_abs]
  have hi := norm_integral_le_of_norm_le
    (f := fun r => M b (t + x r) (t + y r)) (integrable_const (μ := μ) (C * (1 + |Real.log b|)))
    (h.support.mono fun r hs => by
      rw [Real.norm_eq_abs]
      exact he _ hb _ _ ((abs_add_le _ _).trans (add_le_add ht hs.1))
        ((abs_add_le _ _).trans (add_le_add ht hs.2)))
  rw [integral_const, probReal_univ, one_smul] at hi
  exact hi

theorem bounds (h : Label M B μ x y R) (hp : 0 < p) {T : ℝ}
    (hT : 0 ≤ T) (Z : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ T → ∀ z : ℝ, |z| ≤ Z → Real.exp z ≤ B →
      |table M p μ x y (t, z)| ≤ C ∧ |price M p μ x y t z| ≤ C := by
  let _ := probability hp
  obtain ⟨C, hc, he⟩ := h.raw_bound hT
  let g (u : ℝ) := C * (1 + Z + |Real.log u|)
  have hi : Integrable g (law p) :=
    ((integrable_const (1 + Z)).add (log_moment hp)).const_mul C
  let K := |∫ u, g u ∂law p|
  let D := p * (C * (1 + Z) + K)
  refine ⟨max K D, (abs_nonneg _).trans (le_max_left _ _), fun t ht z hz hb => ?_⟩
  have hh : |table M p μ x y (t, z)| ≤ K := by
    rw [h.swap hp hb t, read, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hi ?_).trans (le_abs_self _)
    filter_upwards [Power.support p] with u hu
    rw [Real.norm_eq_abs]
    have hu' : Real.exp z * u ∈ Ioc 0 B :=
      ⟨mul_pos (Real.exp_pos _) hu.1, (mul_le_of_le_one_right (Real.exp_pos _).le hu.2).trans hb⟩
    refine (he t ht _ hu').trans (mul_le_mul_of_nonneg_left ?_ hc)
    rw [Real.log_mul (Real.exp_pos _).ne' hu.1.ne', Real.log_exp, add_assoc 1]
    exact add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add hz le_rfl))
  refine ⟨hh.trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
  have hl := he t ht _ ⟨Real.exp_pos _, hb⟩
  rw [Real.log_exp] at hl
  rw [price, abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
    (hl.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hz) hc)) hh)) hp.le

end Label

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
