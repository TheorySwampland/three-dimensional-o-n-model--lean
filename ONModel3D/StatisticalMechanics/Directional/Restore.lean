module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Restoring the complement of the good set costs its probability
times the full oscillation, ising-ii/random.md, lines 101–106. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open MeasureTheory

variable {X : Type*} [MeasurableSpace X]

private theorem average_sub_le (μ : Measure X) [IsFiniteMeasure μ] {G : Set X}
    (hp : 0 < μ.real G) {f : X → ℝ} (hi : Integrable f μ) {z d : ℝ}
    (hf : ∀ x ∈ G, |f x - z| ≤ d) :
    |(∫ x in G, f x ∂μ) / μ.real G - z| ≤ d := by
  have h : ‖∫ x in G, f x - z ∂μ‖ ≤ d * μ.real G :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      fun x hx => (Real.norm_eq_abs _).trans_le (hf x hx)
  rw [integral_sub hi.restrict (integrable_const _), setIntegral_const, smul_eq_mul,
    Real.norm_eq_abs] at h
  rwa [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp]

theorem restore_le (μ : Measure X) [IsProbabilityMeasure μ] {G : Set X}
    (hG : MeasurableSet G) (hp : 0 < μ.real G) {f : X → ℝ} (hi : Integrable f μ)
    {d : ℝ} (_hd : 0 ≤ d) (hf : ∀ x y, |f x - f y| ≤ d) :
    |(∫ x, f x ∂μ) - (∫ x in G, f x ∂μ) / μ.real G| ≤ μ.real Gᶜ * d := by
  let z := (∫ x in G, f x ∂μ) / μ.real G
  have h : ∀ᵐ x ∂μ, ‖f x - z‖ ≤ d := by
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact average_sub_le μ hp hi fun y _ => hf y x
  have he : (∫ x in G, f x - z ∂μ) = 0 := by
    rw [integral_sub hi.restrict (integrable_const _), setIntegral_const, smul_eq_mul,
      show μ.real G * z = _ from mul_div_cancel₀ _ hp.ne', sub_self]
  have hb := norm_integral_sub_setIntegral_le h hG
    (show Integrable (fun x => f x - z) μ from hi.sub (integrable_const _))
  rw [he, sub_zero, integral_sub hi (integrable_const _), integral_const, probReal_univ,
    one_smul, Real.norm_eq_abs] at hb
  exact hb

theorem averages_le (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G : Set X} (hp : 0 < μ.real G) (hq : 0 < ν.real G) {f : X → ℝ}
    (hi : Integrable f μ) (hj : Integrable f ν) {g : ℝ}
    (hf : ∀ x ∈ G, ∀ y ∈ G, |f x - f y| ≤ g) :
    |(∫ x in G, f x ∂μ) / μ.real G - (∫ x in G, f x ∂ν) / ν.real G| ≤ g := by
  refine average_sub_le μ hp hi fun x hx => ?_
  rw [abs_sub_comm]
  exact average_sub_le ν hq hj fun y hy => hf y hy x hx

end QFTModel.ONModel3D.StatisticalMechanics.Directional
