module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Pressure

/-! Explicit even-moment growth from the Laplace bound. Optimizing the
scale to order √m gives bounds of order √m in the L^(2m) norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Topology

private theorem factorial_estimate (m : ℕ) :
    ((2*m).factorial : ℝ) ≤ (4 * m)^m * (m : ℝ)^m := by
  calc
    _ ≤ ((2*m : ℕ) : ℝ)^(2*m) := by exact_mod_cast Nat.factorial_le_pow (2*m)
    _ = (4 * m)^m * (m : ℝ)^m := by
      rw [pow_mul, ← mul_pow]
      push_cast
      congr 1
      ring

/-- Bound both signs at the same real parameter before optimizing. -/
private theorem scaled_even_le {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (ρ : ProbabilityMeasure Ω)
    {X : Ω → ℝ} (hX : Continuous X) {B : ℝ}
    (he : ∀ t : ℝ, (∫ ω, Real.exp (t * X ω) ∂ρ.toMeasure) ≤ Real.exp ((t * B)^2))
    (t : ℝ) (m : ℕ) :
    t^(2*m) * (∫ ω, (X ω)^(2*m) ∂ρ.toMeasure) ≤
      ((2*m).factorial : ℝ) * (2 * Real.exp ((t * B)^2)) := by
  let Y (r : ℝ) (ω : Ω) := Real.exp (r * X ω)
  have hi (r : ℝ) : Integrable (Y r) ρ.toMeasure :=
    (Real.continuous_exp.comp (continuous_const.mul hX)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hc : Continuous fun ω => t^(2*m) * (X ω)^(2*m) :=
    continuous_const.mul (hX.pow _)
  rw [← integral_const_mul]
  have hf : 0 < ((2*m).factorial : ℝ) := by positivity
  refine (integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hi t).add (hi (-t))).const_mul ((2*m).factorial : ℝ)) ?_).trans ?_
  · intro ω
    have h := (Real.pow_div_factorial_le_exp _ (abs_nonneg (t * X ω)) (2*m)).trans
      (Real.exp_abs_le _)
    rw [(even_two_mul m).pow_abs, div_le_iff₀ hf, mul_pow, mul_comm _ ((2*m).factorial : ℝ),
      ← neg_mul] at h
    exact h
  · simp only [Pi.add_apply, integral_const_mul, integral_add (hi t) (hi (-t))]
    have hneg := he (-t)
    rw [neg_mul, neg_sq] at hneg
    rw [two_mul (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (add_le_add (he t) hneg) hf.le

/-- A Laplace estimate and the degenerate second-moment case imply
a uniform explicit bound at every even order, including order zero. -/
theorem even_integral_le_of_exp {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (ρ : ProbabilityMeasure Ω)
    {X : Ω → ℝ} (hX : Continuous X) {B : ℝ} (hB : 0 ≤ B)
    (hs : (∫ ω, (X ω)^2 ∂ρ.toMeasure) ≤ B^2)
    (he : ∀ t : ℝ, (∫ ω, Real.exp (t * X ω) ∂ρ.toMeasure) ≤ Real.exp ((t * B)^2))
    (m : ℕ) :
    (∫ ω, (X ω)^(2*m) ∂ρ.toMeasure) ≤ 2 * (4 * Real.exp 1 * m)^m * B^(2*m) := by
  by_cases hm : m = 0
  · subst m
    norm_num
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  rcases hB.eq_or_lt with hz | hpos
  · subst B
    have hzero : (∫ ω, (X ω)^2 ∂ρ.toMeasure) = 0 :=
      le_antisymm (by simpa using hs) (integral_nonneg fun _ => sq_nonneg _)
    have ha := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X ω))
      ((hX.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))).mp hzero
    have hb : (∫ ω, (X ω)^(2*m) ∂ρ.toMeasure) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ha] with ω hω
      rw [sq_eq_zero_iff.mp hω, zero_pow (by omega : 2*m ≠ 0)]
      rfl
    rw [hb]
    positivity
  let t := Real.sqrt m / B
  have ht : (t * B)^2 = (m : ℝ) := by
    unfold t
    rw [div_mul_cancel₀ _ hpos.ne', Real.sq_sqrt hm'.le]
  have ht' : t^(2*m) * B^(2*m) = (m : ℝ)^m := by rw [← mul_pow, pow_mul, ht]
  have htp : 0 < t := div_pos (Real.sqrt_pos.mpr hm') hpos
  apply (mul_le_mul_iff_right₀ (pow_pos htp (2*m))).mp
  refine (scaled_even_le ρ hX he t m).trans ?_
  rw [ht, show Real.exp (m : ℝ) = (Real.exp 1)^m by simp]
  refine (mul_le_mul_of_nonneg_right (factorial_estimate m) (by positivity)).trans ?_
  rw [show t^(2*m) * (2 * (4 * Real.exp 1 * m)^m * B^(2*m)) =
    2 * (4 * Real.exp 1 * m)^m * (t^(2*m) * B^(2*m)) by ring, ht']
  simp only [mul_pow]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
