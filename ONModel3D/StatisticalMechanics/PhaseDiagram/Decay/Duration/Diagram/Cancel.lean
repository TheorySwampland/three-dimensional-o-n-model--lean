module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Spread

/-! Stability of the cancellation in the square sum under small perturbations of the first
two coefficients. This is used after choosing the number of auxiliary sites, before taking
the final interpolation at the lattice level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram


variable {M A B X Y Z x y U : ℝ}

/-- Accuracy required in each term with zero or one additional label. -/
def accuracy (A : ℝ) : ℝ := 1 / (2 * (A + 1) ^ 2)

theorem accuracy_pos (hA : 0 ≤ A) : 0 < accuracy A := by
  unfold accuracy
  positivity

theorem accuracy_le (hA : 0 ≤ A) : accuracy A ≤ 1 / 2 :=
  div_le_div_of_nonneg_left zero_le_one two_pos (by nlinarith)

theorem leading (hA : 0 ≤ A) (hM : 1 ≤ M) (hU : |U - M| ≤ accuracy A) :
    1 / 2 ≤ U ∧ M ≤ 2 * U ∧ U ≤ 2 * M := by
  have h1 := abs_le.mp (hU.trans (accuracy_le hA))
  constructor
  · linarith
  · constructor <;> linarith

theorem first_error (hA : 0 ≤ A) (hM : 1 ≤ M) (hU : |U - M| ≤ accuracy A)
    (hx : |x| ≤ A) (hX : |X - x * M| ≤ accuracy A) :
    |X - x * U| ≤ U / (A + 1) ∧ |X| ≤ (A + 1) * U := by
  have hu := (leading hA hM hU).1
  have he : |X - x * U| ≤ U / (A + 1) := by
    rw [show X - x * U = X - x * M - x * (U - M) by ring]
    refine (abs_sub _ _).trans ((add_le_add hX (show |x * (U - M)| ≤ A * accuracy A from ?_)).trans ?_)
    · rw [abs_mul]
      exact mul_le_mul hx hU (abs_nonneg _) hA
    · rw [show accuracy A + A * accuracy A = (1 / 2) / (A + 1) by
        unfold accuracy
        field_simp
        ring]
      exact div_le_div_of_nonneg_right hu (by positivity)
  refine ⟨he, ?_⟩
  have h1 := (abs_sub_abs_le_abs_sub X (x * U)).trans he
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ U)] at h1
  have h2 : U / (A + 1) ≤ U := div_le_self (by linarith) (by linarith)
  nlinarith

theorem second_error (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 1 ≤ M) (hU : |U - M| ≤ accuracy A)
    (hx : |x| ≤ A) (hy : |y| ≤ A) (hZ : |Z - x * y * M| ≤ B * M) :
    |Z - x * y * U| ≤ (2 * B + 1) * U := by
  obtain ⟨hu, hu', _⟩ := leading hA hM hU
  have h1 : |x * y * (U - M)| ≤ U := by
    rw [abs_mul, abs_mul]
    refine (mul_le_mul (mul_le_mul hx hy (abs_nonneg _) hA) hU (abs_nonneg _)
      (mul_nonneg hA hA)).trans (le_trans ?_ hu)
    rw [accuracy, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [show Z - x * y * U = Z - x * y * M - x * y * (U - M) by ring]
  exact (abs_sub _ _).trans ((add_le_add hZ h1).trans (by nlinarith))

theorem cancel_pair (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 1 ≤ M) (hU : |U - M| ≤ accuracy A)
    (hx : |x| ≤ A) (hy : |y| ≤ A) (hX : |X - x * M| ≤ accuracy A)
    (hY : |Y - y * M| ≤ accuracy A) (hZ : |Z - x * y * M| ≤ B * M) :
    X * Y - Z * U ≤ (2 * B + 3) * U ^ 2 := by
  obtain ⟨h1, _⟩ := first_error hA hM hU hx hX
  obtain ⟨h2, h3⟩ := first_error hA hM hU hy hY
  have h4 := second_error hA hB hM hU hx hy hZ
  have hu : 0 < U := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (leading hA hM hU).1
  have step {p q : ℝ} (hp : |p| ≤ U / (A + 1)) (hq : |q| ≤ (A + 1) * U) :
      p * q ≤ U ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul hp hq (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  have h5 : |x * U| ≤ (A + 1) * U := by
    rw [abs_mul, abs_of_pos hu]
    exact mul_le_mul_of_nonneg_right (by linarith) hu.le
  have h6 := mul_le_mul_of_nonneg_right (abs_le.mp h4).1 hu.le
  linarith only [step h1 h3, step h2 h5, h6]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
