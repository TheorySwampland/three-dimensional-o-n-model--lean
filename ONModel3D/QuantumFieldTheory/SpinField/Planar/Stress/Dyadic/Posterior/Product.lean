module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Moment

/-! Products and sums of posterior moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

open Filter

variable {ν : ProbabilityMeasure Ω} {S : I → Ω → ℝ} {y : I → ℝ}
    {X Y Z : Ω → ℝ} {A B C : ℝ} {d n : ℕ}

namespace Bound

private theorem of_majorant (hS : ∀ i, Measurable (S i)) (hX : Measurable X)
    {F : Ω → ℝ} (hi : Integrable F ν.toMeasure)
    (hp : ∀ ω, |X ω| ^ d * likelihood S y ω ≤ F ω)
    (ha : (∫ ω, F ω ∂ν.toMeasure) ≤ A * ∫ ω, likelihood S y ω ∂ν.toMeasure) :
    Bound ν S y X d A := by
  have hu : Integrable (fun ω => |X ω| ^ d * likelihood S y ω) ν.toMeasure :=
    hi.mono_nonneg ((((continuous_abs.measurable.comp hX).pow_const d).mul
      (measurable_likelihood hS y)).aestronglyMeasurable)
      (Eventually.of_forall fun ω => mul_nonneg (by positivity) (likelihood_pos S y ω).le)
      (Eventually.of_forall hp)
  exact ⟨hX, hu, (integral_mono hu hi hp).trans ha⟩

theorem coordinate (ν : ProbabilityMeasure Ω) (hS : ∀ i, Measurable (S i))
    (y : I → ℝ) (i : I) (d : ℕ) :
    Bound ν S y (fun _ => y i) d (Real.sqrt (size y) ^ d) := by
  have hi := integrable_likelihood ν hS y
  have he : |y i| ≤ Real.sqrt (size y) :=
    abs_le.mpr ((Real.sq_le (size_pos y).le).mp (sq_le_size y i))
  refine ⟨measurable_const, hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) he d)
    (evidence_pos ν hS y).le

private theorem combine (hx : Bound ν S y X n A) (hy : Bound ν S y Y n B)
    (hS : ∀ i, Measurable (S i)) (hz : Measurable Z) (hC : 0 ≤ C)
    (hp : ∀ ω, |Z ω| ^ d ≤ C * (|X ω| ^ n + |Y ω| ^ n)) :
    Bound ν S y Z d (C * (A + B)) := by
  refine of_majorant hS hz ((hx.integrable.add hy.integrable).const_mul C)
    (fun ω => (mul_le_mul_of_nonneg_right (hp ω) (likelihood_pos S y ω).le).trans_eq ?_) ?_
  · rw [mul_assoc, add_mul, Pi.add_apply]
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hx.integrable hy.integrable, mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add hx.le hy.le) hC

private theorem sum_aux (x z : ℝ) (d : ℕ) :
    (|x| + |z|) ^ d ≤ 2 ^ d * (|x| ^ d + |z| ^ d) := by
  have he : |x| + |z| ≤ 2 * max |x| |z| := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  apply (pow_le_pow_left₀ (by positivity) he d).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |x| |z| with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

theorem add (hx : Bound ν S y X d A) (hy : Bound ν S y Y d B)
    (hS : ∀ i, Measurable (S i)) : Bound ν S y (X + Y) d (2 ^ d * (A + B)) :=
  hx.combine hy hS (hx.measurable.add hy.measurable) (by positivity) fun ω =>
    (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le (X ω) (Y ω)) d).trans (sum_aux _ _ _)

theorem sub (hx : Bound ν S y X d A) (hy : Bound ν S y Y d B)
    (hS : ∀ i, Measurable (S i)) : Bound ν S y (X - Y) d (2 ^ d * (A + B)) :=
  hx.combine hy hS (hx.measurable.sub hy.measurable) (by positivity) fun ω =>
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sub (X ω) (Y ω)) d).trans (sum_aux _ _ _)

theorem mul (hx : Bound ν S y X (2 * d) A) (hy : Bound ν S y Y (2 * d) B)
    (hS : ∀ i, Measurable (S i)) : Bound ν S y (X * Y) d (A + B) := by
  rw [← one_mul (A + B)]
  refine hx.combine hy hS (hx.measurable.mul hy.measurable) zero_le_one fun ω => ?_
  rw [Pi.mul_apply, abs_mul, mul_pow, mul_comm (2 : ℕ), pow_mul, pow_mul, one_mul]
  nlinarith [sq_nonneg (|X ω| ^ d - |Y ω| ^ d)]

private theorem product_three (x y z : ℝ) :
    |x * y * z| ≤ |x| ^ 3 + |y| ^ 3 + |z| ^ 3 := by
  let m := max (max |x| |y|) |z|
  have hx : |x| ≤ m := le_max_of_le_left (le_max_left _ _)
  have hy : |y| ≤ m := le_max_of_le_left (le_max_right _ _)
  have hz : |z| ≤ m := le_max_right _ _
  have hm : 0 ≤ m := (abs_nonneg x).trans hx
  rw [abs_mul, abs_mul]
  calc
    _ ≤ m * m * m := by gcongr
    _ = m ^ 3 := by ring
    _ ≤ _ := by
      unfold m
      rcases le_total (max |x| |y|) |z| with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (by positivity)
      rw [max_eq_left h]
      apply le_add_of_le_of_nonneg _ (by positivity)
      rcases le_total |x| |y| with h' | h'
      · rw [max_eq_right h']
        exact le_add_of_nonneg_left (by positivity)
      rw [max_eq_left h']
      exact le_add_of_nonneg_right (by positivity)

theorem triple (hx : Bound ν S y X 3 A) (hy : Bound ν S y Y 3 B)
    (hz : Bound ν S y Z 3 C) (hS : ∀ i, Measurable (S i)) :
    Bound ν S y (X * Y * Z) 1 (A + B + C) := by
  refine of_majorant hS ((hx.measurable.mul hy.measurable).mul hz.measurable)
    ((hx.integrable.add hy.integrable).add hz.integrable) ?_ ?_
  · intro ω
    simp only [Pi.mul_apply, Pi.add_apply, pow_one, ← add_mul]
    exact mul_le_mul_of_nonneg_right (product_three _ _ _) (likelihood_pos S y ω).le
  · rw [integral_add' (hx.integrable.add hy.integrable) hz.integrable,
      integral_add' hx.integrable hy.integrable, add_mul, add_mul]
    exact add_le_add (add_le_add hx.le hy.le) hz.le

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
