module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law.Chain

/-! Transferring the reflection bound for a polynomial test of the times to
the same test of the bounded reciprocal weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law

open Finset MeasureTheory Filter
open Polynomial
open scoped Classical ENNReal Topology

variable {Ω : Type} [MeasurableSpace Ω] {m : Measure Ω} [IsFiniteMeasure m]
  {A A' U U' : Ω → ℝ} {δ M e : ℝ}

theorem linear_error (hδ : 0 < δ) (u : ℝ) {v : ℝ} (hv : |v| ≤ M) :
    2 * v * u ≤ δ + M ^ 2 / δ * u ^ 2 := by
  have h1 := sq_le_sq.mpr (hv.trans (le_abs_self _))
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg u)
  apply le_of_mul_le_mul_left _ hδ
  rw [mul_add, ← mul_assoc δ (_ / δ), mul_div_cancel₀ _ hδ.ne']
  nlinarith [sq_nonneg (δ - v * u)]

theorem product_error (hδ : 0 < δ) (a a' : ℝ) {u u' : ℝ} (hu : |u| ≤ M) (hu' : |u'| ≤ M) :
    a * a' ≤ u * u' + δ + (1 + M ^ 2 / δ) * ((a - u) ^ 2 + (a' - u') ^ 2) := by
  have h1 := linear_error hδ (a - u) hu'
  have h2 := linear_error hδ (a' - u') hu
  have h3 : 0 ≤ M ^ 2 / δ * ((a - u) ^ 2 + (a' - u') ^ 2) := by positivity
  nlinarith [sq_nonneg (a - u - (a' - u'))]

theorem compare_product (hδ : 0 < δ) (hi : Integrable (fun ω => A ω * A' ω) m)
    (hU : Integrable (fun ω => U ω * U' ω) m)
    (hu : ∀ᵐ ω ∂m, |U ω| ≤ M) (hu' : ∀ᵐ ω ∂m, |U' ω| ≤ M)
    (ha : Integrable (fun ω => (A ω - U ω) ^ 2) m ∧ ∫ ω, (A ω - U ω) ^ 2 ∂m ≤ e)
    (ha' : Integrable (fun ω => (A' ω - U' ω) ^ 2) m ∧ ∫ ω, (A' ω - U' ω) ^ 2 ∂m ≤ e) :
    ∫ ω, A ω * A' ω ∂m ≤ ∫ ω, U ω * U' ω ∂m + m.real Set.univ * δ + (1 + M ^ 2 / δ) * (e + e) := by
  let L := 1 + M ^ 2 / δ
  have h1 := hU.add (integrable_const δ)
  have h2 := (ha.1.add ha'.1).const_mul L
  have h3 := integral_mono_ae hi (h1.add h2) ((hu.and hu').mono fun ω hω =>
    product_error hδ (A ω) (A' ω) hω.1 hω.2)
  rw [integral_add' h1 h2, integral_add' hU (integrable_const _), integral_const, smul_eq_mul,
    integral_const_mul, integral_add' ha.1 ha'.1] at h3
  exact h3.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add ha.2 ha'.2)
    (by unfold L; positivity)) _)

theorem compare_mean [IsProbabilityMeasure m] (hδ : 0 < δ) (hi : Integrable A m)
    {c : ℝ} (hc : |c| ≤ M) (ha : Integrable (fun ω => (A ω - c) ^ 2) m ∧
      ∫ ω, (A ω - c) ^ 2 ∂m ≤ e) :
    c ^ 2 ≤ (∫ ω, A ω ∂m) ^ 2 + (δ + M ^ 2 / δ * e) := by
  have h1 := integral_mono ((hi.sub (integrable_const c)).const_mul (2 * -c))
    ((integrable_const δ).add (ha.1.const_mul (M ^ 2 / δ)))
    fun ω => linear_error hδ (A ω - c) (show |-c| ≤ M by rwa [abs_neg])
  rw [integral_const_mul, integral_sub' hi (integrable_const _), integral_add' (integrable_const _)
    (ha.1.const_mul _), integral_const_mul] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  nlinarith [mul_le_mul_of_nonneg_left ha.2 (by positivity : 0 ≤ M ^ 2 / δ),
    sq_nonneg ((∫ ω, A ω ∂m) - c)]

/-- A compact bound for the actual test. -/
theorem test_bound (p : ℝ[X]) (κ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc 0 κ⁻¹, |p.eval x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 κ⁻¹) p.continuous.continuousOn
  exact ⟨max 0 M, le_max_left _ _, fun x hx => by
    rw [← Real.norm_eq_abs]
    exact (hM x hx).trans (le_max_right _ _)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law
end
