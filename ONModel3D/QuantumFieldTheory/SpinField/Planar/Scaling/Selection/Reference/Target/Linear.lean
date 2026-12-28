module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Iteration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Only the small high-sector remainder is iterated in the magnetic
first variation. At each level the low projection can be read from a
fresh local representative of the same exterior functionals. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target

open Filter Tuning

variable {m j : ℕ} {u ε : ℝ}

theorem step (h : j < m) : size ε u m j = u * size ε u m (j+1) := by
  unfold size
  rw [show m-j = (m-(j+1))+1 by omega, pow_succ]
  ring

variable {V E H : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]

/-- Linear propagation with a source projection computed independently
at each resolution. The norm of the full step may be large. -/
theorem linear {D : ∀ i, V i →L[ℝ] V (i+1)} {Q : ∀ i, V i →L[ℝ] E i}
    {y : ∀ i, V i} {A C P K : ℝ}
    (hu : 0 ≤ u) (he : 0 ≤ ε) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (ha : u * (C * P + K * A) ≤ A)
    (h0 : ‖y 0‖ ≤ A * size ε u m 0)
    (hy : ∀ i < m, y (i+1) = D i (y i))
    (hq : ∀ i < m, ‖Q i (y i)‖ ≤ P * size ε u m i)
    (hd : ∀ i < m, ∀ x, ‖D i x‖ ≤ C * ‖Q i x‖ + K * ‖x‖) (hj : j ≤ m) :
    ‖y j‖ ≤ A * size ε u m j := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    rw [hy j hj]
    refine (hd j hj _).trans ((add_le_add
      (mul_le_mul_of_nonneg_left (hq j hj) hc)
      (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) hk)).trans ?_)
    rw [step hj]
    have hs : 0 ≤ size ε u m (j+1) := mul_nonneg he (pow_nonneg hu _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hs)
    exact le_of_eq (by ring)

/-- The exterior agreement can begin at a different radius at every
level. No minimum nonzero coefficient of the elementary source is used. -/
theorem representative {Q : ∀ i, V i →L[ℝ] E i} {S : ∀ i, E i →L[ℝ] V i}
    {R : ∀ i, ℕ → V i →L[ℝ] H i} {r l : ℕ → ℝ} {x y : ∀ i, V i} {P B : ℝ}
    (h : ∀ i < m, Band (Q i) (S i) (R i) (r i) (l i))
    (ht : ∀ i < m, ∀ᶠ n in atTop, R i n (y i) = R i n (x i))
    (hq : ∀ i < m, ‖Q i‖ ≤ P) (hx : ∀ i < m, ‖x i‖ ≤ B * size ε u m i) :
    ∀ i < m, ‖Q i (y i)‖ ≤ P*B * size ε u m i := by
  intro i hi
  rw [mul_assoc]
  exact (h i hi).low_bound (ht i hi) (hq i hi) (hx i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target
