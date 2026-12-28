module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combining the even, first-harmonic and higher-harmonic estimates
before the final parent average. The coefficients can depend on the
radii, while the moment order remains arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory

private theorem three_power {a b c e : ℝ} {p : ℕ} (hp : Even p)
    (he : 0 ≤ e) (hu : e ≤ a + b + c) :
    e ^ p ≤ (3 * a) ^ p + (3 * b) ^ p + (3 * c) ^ p := by
  by_cases ha : e ≤ 3 * a
  · exact ((pow_le_pow_left₀ he ha p).trans
      (le_add_of_nonneg_right (hp.pow_nonneg _))).trans
        (le_add_of_nonneg_right (hp.pow_nonneg _))
  by_cases hb : e ≤ 3 * b
  · exact ((pow_le_pow_left₀ he hb p).trans
      (le_add_of_nonneg_left (hp.pow_nonneg _))).trans
        (le_add_of_nonneg_right (hp.pow_nonneg _))
  have hc : e ≤ 3 * c := by linarith only [ha, hb, hu]
  exact (pow_le_pow_left₀ he hc p).trans
    (le_add_of_nonneg_left (add_nonneg (hp.pow_nonneg _) (hp.pow_nonneg _)))

theorem integral_three_power {Z : Type} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (ρ : Measure Z) [IsProbabilityMeasure ρ] {f g e : Z → ℝ}
    {a b c A B : ℝ} {p : ℕ} (hp : Even p) (hp' : p ≠ 0)
    (hf : Continuous f) (hg : Continuous g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he : ∀ z, 0 ≤ e z) (hu : ∀ z, e z ≤ a * f z + b * g z + c)
    (h₁ : (∫ z, f z ^ p ∂ρ) ≤ A ^ p)
    (h₂ : (∫ z, g z ^ p ∂ρ) ≤ B ^ p) :
    (∫ z, e z ^ p ∂ρ) ≤ (3 * a * A + 3 * b * B + 3 * c) ^ p := by
  have hi : Integrable (fun z => f z ^ p) ρ :=
    (hf.pow p).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun z => g z ^ p) ρ :=
    (hg.pow p).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hk : Integrable (fun z => (3 * a) ^ p * f z ^ p + (3 * b) ^ p * g z ^ p) ρ :=
    (hi.const_mul _).add (hj.const_mul _)
  have hu' (z : Z) : e z ^ p ≤ (3 * a) ^ p * f z ^ p +
      (3 * b) ^ p * g z ^ p + (3 * c) ^ p := by
    rw [← mul_pow, ← mul_pow, mul_assoc 3 a, mul_assoc 3 b]
    exact three_power hp (he z) (hu z)
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => hp.pow_nonneg (e z))
    (hk.add (integrable_const _))
    (ae_of_all _ hu')).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hk (integrable_const _),
    integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul]
  refine le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (hp.pow_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ (hp.pow_nonneg _))) le_rfl) ?_
  rw [← mul_pow, ← mul_pow]
  exact (add_le_add (pow_add_pow_le (by positivity) (by positivity) hp') le_rfl).trans
    (pow_add_pow_le (by positivity) (by positivity) hp')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
