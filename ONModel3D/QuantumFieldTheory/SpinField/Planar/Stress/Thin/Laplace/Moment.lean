module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Weak

/-! # Even moments at a prescribed variance scale -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {A V : ℝ}

private theorem power_le_exp_pair (x : ℝ) (m : ℕ) :
    x^(2*m) ≤ ((2*m).factorial : ℝ) * (Real.exp x + Real.exp (-x)) := by
  have he : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hm := (div_le_iff₀ (by positivity)).mp
    ((Real.pow_div_factorial_le_exp _ (abs_nonneg x) (2*m)).trans he)
  rwa [pow_mul, sq_abs, ← pow_mul, mul_comm _ ((2*m).factorial : ℝ)] at hm

/-- The variance parameter may vanish. A limit from larger scales
avoids a separate nondegeneracy assumption. -/
theorem even_of_exp (hA : 0 ≤ A) (hV : 0 ≤ V)
    (h : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) μ ∧
      (∫ ω, Real.exp (t * X ω) ∂μ) ≤ Real.exp (A * t^2 * V)) (m : ℕ) :
    (∫ ω, X ω^(2*m) ∂μ) ≤ ((2*m).factorial : ℝ) * (2 * Real.exp A) * V^m := by
  let K : ℝ := (2*m).factorial
  have hk : 0 < K := by unfold K; positivity
  have ht : Tendsto (fun a : ℝ => K * (2 * Real.exp A) * a^m) (𝓝[>] V)
      (𝓝 (K * (2 * Real.exp A) * V^m)) :=
    (show Continuous fun a : ℝ => K * (2 * Real.exp A) * a^m by fun_prop).continuousWithinAt
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hva : V < a := ha
  have ha' := hV.trans_lt hva
  let t := Real.sqrt a⁻¹
  have ht' : t^2 = a⁻¹ := Real.sq_sqrt (inv_nonneg.mpr ha'.le)
  have he (ω : Ω) : (a⁻¹)^m * X ω^(2*m) ≤
      K * (Real.exp (t * X ω) + Real.exp (-t * X ω)) := by
    have hz := power_le_exp_pair (t * X ω) m
    rwa [mul_pow, pow_mul t, ht', ← neg_mul] at hz
  have hn (ω : Ω) : 0 ≤ (a⁻¹)^m * X ω^(2*m) := by
    rw [pow_mul]
    positivity
  have hi := integral_mono_of_nonneg (ae_of_all μ hn)
    (((h t).1.add (h (-t)).1).const_mul K) (ae_of_all μ he)
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_const_mul, integral_add (h t).1 (h (-t)).1,
    inv_pow, inv_mul_le_iff₀ (pow_pos ha' _)] at hi
  have hu : Real.exp (A * t^2 * V) ≤ Real.exp A := by
    rw [ht', mul_assoc]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right hA
      (inv_mul_le_one_of_le₀ hva.le ha'.le))
  have hsum := add_le_add ((h t).2.trans hu)
    ((h (-t)).2.trans (by simpa only [neg_sq] using hu))
  rw [← two_mul] at hsum
  refine hi.trans ?_
  rw [mul_comm _ (a^m)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hk.le)
    (pow_nonneg ha'.le _)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
