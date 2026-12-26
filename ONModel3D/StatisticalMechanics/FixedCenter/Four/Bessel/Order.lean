module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel.Wronskian
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds for the conditional mean as a function of the absolute net
flow. Adjacent orders in the arrow recurrence give the square-root
upper bound and the lower bound by the strength minus one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel

variable {d : ℝ} {i j : ℕ}

theorem psi_mono (hd : 0 < d) : Monotone (psi d) := by
  intro j i hij
  have h := wronskian_nonneg hd hij
  rw [wronskian_eq hd] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h (product_pos hd i j))

theorem psi_diff (hd : 0 < d) (hij : j ≤ i) : psi d i - psi d j ≤ (i : ℝ) - j := by
  have h := wronskian_le hd hij
  rw [wronskian_eq hd] at h
  exact (mul_le_mul_iff_left₀ (product_pos hd i j)).mp h

theorem psi_lipschitz (hd : 0 < d) (j k : ℕ) : |psi d j - psi d k| ≤ |(j : ℝ) - k| := by
  rcases le_total k j with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (psi_mono hd h)),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    exact psi_diff hd h
  · rw [abs_sub_comm, abs_sub_comm (j : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (psi_mono hd h)),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    exact psi_diff hd h

theorem psi_sq_le (hd : 0 < d) (j : ℕ) : psi d j ^ 2 ≤ (j : ℝ) ^ 2 + d ^ 2 := by
  have h := psi_mono hd (Nat.le_succ j)
  have hx := mul_le_mul_of_nonneg_left (add_le_add h (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_succ j)))
    (sub_nonneg.mpr (psi_ge hd j))
  rw [psi_recurrence hd] at hx
  nlinarith only [hx]

theorem psi_le (hd : 0 < d) (j : ℕ) :
    psi d j ≤ Real.sqrt ((j : ℝ) ^ 2 + d ^ 2) :=
  Real.le_sqrt_of_sq_le (psi_sq_le hd j)

theorem psi_le_add (hd : 0 < d) (j : ℕ) : psi d j ≤ (j : ℝ) + d := by
  refine (psi_le hd j).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  nlinarith only [mul_nonneg (Nat.cast_nonneg j) hd.le]

theorem psi_zero_ge (hd : 0 < d) (j : ℕ) : d - 1 ≤ psi d j := by
  have hs : psi d (j + 1) ≤ psi d j + 1 := by
    have h := psi_diff hd (Nat.le_succ j)
    push_cast at h
    linarith
  have hx := mul_le_mul_of_nonneg_left (add_le_add_left hs ((j + 1 : ℕ) : ℝ))
    (sub_nonneg.mpr (psi_ge hd j))
  have hy := psi_recurrence hd j
  push_cast at hx hy
  apply sub_le_iff_le_add.mpr
  apply (sq_le_sq₀ hd.le (add_nonneg (psi_nonneg hd j) zero_le_one)).mp
  nlinarith only [hx, hy, sq_nonneg ((j : ℝ) + 1)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel
end
