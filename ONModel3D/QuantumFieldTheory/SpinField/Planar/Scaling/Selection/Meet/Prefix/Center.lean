module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix.Resample
import Mathlib.Tactic.Ring

/-! Center each prospective test using the old local record. This
lets an arbitrary approximate kernel replace the true conditional row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix

open Sparse Filter Finset
open scoped Classical

namespace Reading

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} (V : Reading T) (p : Law Ω)
    (i : ℕ)

/-- Average the old full prefix conditionally on its local part.
The prospective local symbol u is held fixed. -/
def center (φ : T.Key i → V.New i → ℝ) (y : T.Key i) (u : V.New i) :=
  (collect (V.old i) p.prob (V.before i y))⁻¹ *
    ∑ x with V.old i x = V.before i y, p.prob x * φ (T.key i x) u

theorem center_bound {φ : T.Key i → V.New i → ℝ} (hφ : ∀ y u, |φ y u| ≤ 1)
    (y : T.Key i) (u : V.New i) : |V.center p i φ y u| ≤ 1 := by
  have hn := collect_nonneg p (V.old i) (V.before i y)
  rw [center, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn)]
  rcases hn.eq_or_lt with h | h
  · rw [← h, inv_zero, zero_mul]
    exact zero_le_one
  rw [inv_mul_le_iff₀ h, mul_one]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul, abs_of_nonneg (p.nonneg x)]
  exact mul_le_of_le_one_right (p.nonneg x) (hφ _ _)

theorem centered (φ : T.Key i → V.New i → ℝ) (x : Ω) (u : V.New i) :
    p.prob x * V.center p i φ (T.key i x) u =
      ∑ y, V.shuffle p i x y * φ (T.key i y) u := by
  rw [center, show V.before i (T.key i x) = V.old i x from rfl, sum_filter,
    mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold shuffle
  split <;> ring

theorem projection (φ : T.Key i → V.New i → ℝ) :
    ∑ x, p.prob x * V.center p i φ (T.key i x) (V.joint i x) =
      ∑ y, p.prob y * V.conditional p i φ (T.key i y) := by
  simp_rw [V.centered p i φ, V.shuffled p i φ]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [V.shuffle_symm]

theorem fixed (φ : T.Key i → V.New i → ℝ) (u : V.New i) (k : V.Old i → ℝ) :
    ∑ x, p.prob x * (k (V.old i x) * V.center p i φ (T.key i x) u) =
      ∑ x, p.prob x * (k (V.old i x) * φ (T.key i x) u) := by
  have h (x : Ω) : p.prob x * (k (V.old i x) * V.center p i φ (T.key i x) u) =
      ∑ y, V.shuffle p i x y * (k (V.old i y) * φ (T.key i y) u) := by
    rw [mul_left_comm, V.centered, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases he : V.old i y = V.old i x
    · rw [he, mul_left_comm]
    simp only [shuffle, ite_eq_right he, zero_mul, mul_zero]
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by rw [← sum_mul, V.shuffle_second]

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix
