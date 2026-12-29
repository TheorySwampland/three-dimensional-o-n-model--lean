module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Control

/-! The stereographic source has a uniform square exponential moment
under the actual field law. Both real components contribute to the
complex second moment in the positive-window estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Scaling MeasureTheory Set
open Stress.Fixed.Construction
open scoped ComplexConjugate

variable {μ : FieldLaw 2} {Δ : ℝ}

private theorem second_moment (hu : Stress.UnitCovariance μ Δ) (hm : FirstZero.RegularLaw μ)
    (n : ℕ) :
    (Collision.moment μ [test (3-Δ) n] [test (3-Δ) n]).re = 2 * ∫ x, pair Δ n n x := by
  let q := test (3-Δ) n
  have h₀ := hu 0 0 q q
  have h₁ := hu 1 1 q q
  simp only [ite_true] at h₀ h₁
  have hi : Integrable (fun ω => magnetic ω q * starRingEnd ℂ (magnetic ω q)) μ.toMeasure := by
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
      Collision.integrable_word hm.products [q] [q]
  have hparts (ω : Field 2) : (magnetic ω q * starRingEnd ℂ (magnetic ω q)).re =
      ω (componentTest 0 q) * ω (componentTest 0 q) +
        ω (componentTest 1 q) * ω (componentTest 1 q) := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_apply]
    simp [magnetic, Complex.mul_re, Complex.mul_im]
  change (Collision.moment μ [q] [q]).re = _
  rw [Collision.moment_singleton]
  refine (integral_re hi).symm.trans ?_
  change (∫ ω, (magnetic ω q * starRingEnd ℂ (magnetic ω q)).re ∂μ.toMeasure) = _
  simp only [hparts]
  refine (integral_add h₀.2.1 h₁.2.1).trans ?_
  rw [h₀.2.2, h₁.2.2, two_mul]
  rfl

theorem exponential (hu : Stress.UnitCovariance μ Δ) (hm : FirstZero.RegularLaw μ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    ∃ a B : ℝ, 0 < a ∧ ∀ n : ℕ,
      let f := fun ω : Field 2 => Real.exp (a * (ω (componentTest 0 (test (3-Δ) n))) ^ 2)
      Integrable f μ.toMeasure ∧ (∫ ω, f ω ∂μ.toMeasure) ≤ B := by
  let C := 2 * ∫ x, envelope Δ x
  have hC : 0 ≤ C := mul_nonneg zero_le_two (integral_nonneg fun x =>
    (norm_nonneg _).trans (pair_le hΔ.1 0 0 x))
  refine ⟨Signal.rate C, max 2 C, Signal.rate_pos C, fun n => ?_⟩
  have hcov : (Collision.moment μ [test (3-Δ) n] [test (3-Δ) n]).re ≤ C := by
    rw [second_moment hu hm n]
    exact mul_le_mul_of_nonneg_left (integral_mono (pair_integrable hΔ n n)
      (envelope_integrable hΔ) (fun x => (le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using pair_le hΔ.1 n n x))) zero_le_two
  have h := Stress.Shear.Net.Law.controlled_window hm (valid (3-Δ) n) hC hcov 0
  exact ⟨h.integrable_exp, h.exp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
