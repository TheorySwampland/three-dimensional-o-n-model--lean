module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Measurable

/-! Uniform cubic growth of the second and third score cumulants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

variable {ν : ProbabilityMeasure Ω} {c B : ℝ}
    {S : I × Fin 2 → Ω → ℝ} {V : I → Axis → Fin 2 → Ω → ℝ}

private theorem covariance {X Y XY a b r : ℝ} (hX : |X| ≤ a * r)
    (hY : |Y| ≤ a * r) (hXY : |XY| ≤ b * r ^ 2) :
    |XY - X * Y| ≤ (b + a ^ 2) * r ^ 2 := by
  have hp : |X * Y| ≤ (a * r) * (a * r) := by
    rw [abs_mul]
    exact mul_le_mul hX hY (abs_nonneg _) ((abs_nonneg _).trans hX)
  refine ((abs_sub _ _).trans (add_le_add hXY hp)).trans_eq ?_
  ring

private theorem third {X Y Z XY XZ YZ XYZ a b e r : ℝ} (hX : |X| ≤ a * r)
    (hY : |Y| ≤ a * r) (hZ : |Z| ≤ a * r) (hXY : |XY| ≤ b * r ^ 2)
    (hXZ : |XZ| ≤ b * r ^ 2) (hYZ : |YZ| ≤ b * r ^ 2) (hXYZ : |XYZ| ≤ e * r ^ 3) :
    |XYZ - XY * Z - XZ * Y - YZ * X + 2 * X * Y * Z| ≤
      (e + 3 * b * a + 2 * a ^ 3) * r ^ 3 := by
  have hp {x z : ℝ} (hx : |x| ≤ b * r ^ 2) (hz : |z| ≤ a * r) :
      |x * z| ≤ (b * r ^ 2) * (a * r) := by
    rw [abs_mul]
    exact mul_le_mul hx hz (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hq : |2 * X * Y * Z| ≤ 2 * (a * r) * (a * r) * (a * r) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hr := (abs_nonneg X).trans hX
    gcongr
  have h₁ := (abs_sub _ _).trans (add_le_add hXYZ (hp hXY hZ))
  have h₂ := (abs_sub _ _).trans (add_le_add h₁ (hp hXZ hY))
  have h₃ := (abs_sub _ _).trans (add_le_add h₂ (hp hYZ hX))
  refine ((abs_add_le _ _).trans (add_le_add h₃ hq)).trans_eq ?_
  ring

/-- An explicit constant for both cumulants. -/
def mixedCost (c B : ℝ) : ℝ :=
  let a := scoreCost c B 1
  let b := 2 * scoreCost c B 2
  let e := 3 * scoreCost c B 3
  (b + a ^ 2) + (e + 3 * b * a + 2 * a ^ 3)

theorem mixedCost_pos (hc : 0 < c) (hB : 1 ≤ B) : 0 < mixedCost c B := by
  have h₁ := scoreCost_pos hc hB 1
  have h₂ := scoreCost_pos hc hB 2
  have h₃ := scoreCost_pos hc hB 3
  dsimp only [mixedCost]
  positivity

theorem mixed_bound (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ k, Controlled ν c B (S k)) (hV : ∀ i b j, Controlled ν c B (V i b j))
    (y : I × Fin 2 → ℝ) :
    ∀ (n : ℕ) (i : Fin n → I) (b : Fin n → Axis),
      |mixed ν S V y n i b| ≤ mixedCost c B * size y ^ 3 := by
  have h₁ := scoreCost_pos hc hB 1
  have h₂ := scoreCost_pos hc hB 2
  have h₃ := scoreCost_pos hc hB 3
  have h₄ := mixedCost_pos hc hB
  have hr := size_pos y
  have hm (i : I) (a : Axis) : |posterior ν S y (score S V y i a)| ≤
      scoreCost c B 1 * size y := by
    simpa only [pow_one] using (score_bound hc hB hS hV y i a 1).abs_posterior_le
      (fun k => (hS k).measurable)
  have hp := pair_bound hc hB hS hV y
  have ht := triple_bound hc hB hS hV y
  have hz : |(0 : ℝ)| ≤ mixedCost c B * size y ^ 3 := by rw [abs_zero]; positivity
  rintro (_ | (_ | (_ | (_ | n)))) i b
  · exact hz
  · exact hz
  · refine (covariance (hm (i 0) (b 0)) (hm (i 1) (b 1))
      (hp (i 0) (i 1) (b 0) (b 1))).trans ?_
    dsimp only [mixedCost]
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (pow_le_pow_right₀ (one_le_size y) (by decide)) (by positivity) (by positivity)
  · refine (third (hm (i 0) (b 0)) (hm (i 1) (b 1)) (hm (i 2) (b 2))
      (hp (i 0) (i 1) (b 0) (b 1)) (hp (i 0) (i 2) (b 0) (b 2))
      (hp (i 1) (i 2) (b 1) (b 2))
      (ht (i 0) (i 1) (i 2) (b 0) (b 1) (b 2))).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  · exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
