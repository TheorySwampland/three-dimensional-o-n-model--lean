module

public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Coefficients of operator products along an arc. Multiplication of
the derivative by the parameter preserves the coefficient index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Cauchy product of an operator series with a vector series. -/
def coeffApply (A : ℕ → E →L[ℝ] T) (u : ℕ → E) (k : ℕ) : T :=
  ∑ j ∈ Finset.range (k + 1), A j (u (k - j))

/-- Coefficient of t times the derivative. -/
def euler (u : ℕ → E) (k : ℕ) : E := k • u k

@[simp] theorem coeffApply_zero (A : ℕ → E →L[ℝ] T) (u : ℕ → E) :
    coeffApply A u 0 = A 0 (u 0) := by simp [coeffApply]

omit [NormedSpace ℝ E] in
@[simp] theorem euler_zero (u : ℕ → E) : euler u 0 = 0 := by simp [euler]

theorem coeffApply_leading (A : ℕ → E →L[ℝ] T) {u : ℕ → E} {k : ℕ}
    (hu : ∀ i < k, u i = 0) : coeffApply A u k = A 0 (u k) := by
  unfold coeffApply
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos k)), Nat.sub_zero]
  intro j hjk hj
  rw [Finset.mem_range] at hjk
  rw [hu _ (by omega), map_zero]

theorem coeffApply_add (A : ℕ → E →L[ℝ] T) (u v : ℕ → E) (k : ℕ) :
    coeffApply A (u + v) k = coeffApply A u k + coeffApply A v k := by
  simp only [coeffApply, Pi.add_apply, map_add, Finset.sum_add_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
