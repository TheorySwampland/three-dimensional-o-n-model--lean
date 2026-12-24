module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Basic.ENNReal.Real

/-! Reading a first-order coefficient from bounds with a quadratic remainder -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal

theorem coefficient_le {Z y : ℝ} (hZ : 0 ≤ Z) {M C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ q : ℝ, 0 < q → q ≤ 1 → ENNReal.ofReal (Z + q * y) ≤
      ENNReal.ofReal Z + ENNReal.ofReal q * M + ENNReal.ofReal (q ^ 2) * C) :
    ENNReal.ofReal y ≤ M := by
  by_cases hM : M = ∞
  · exact le_top.trans_eq hM.symm
  have hs {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) : y ≤ M.toReal + C.toReal * q := by
    have h2 := h q h0 h1
    rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul h0.le,
      ← ENNReal.ofReal_mul (sq_nonneg q), ← ENNReal.ofReal_add hZ (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff
        (by positivity)] at h2
    refine le_of_mul_le_mul_left ?_ h0
    linarith
  refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal hM)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hq : 0 < C.toReal + 1 := by positivity
  let q : ℝ := min 1 (ε / (C.toReal + 1))
  have hq0 : 0 < q := lt_min one_pos (div_pos hε hq)
  refine (hs hq0 (min_le_left _ _)).trans (add_le_add le_rfl ?_)
  calc
    C.toReal * q ≤ (C.toReal + 1) * (ε / (C.toReal + 1)) :=
      mul_le_mul (by simp) (min_le_right _ _) hq0.le hq.le
    _ = ε := mul_div_cancel₀ _ hq.ne'

theorem le_coefficient {Z y C : ℝ} (hZ : 0 < Z) (hC : 0 ≤ C) {M : ℝ≥0∞}
    (h : ∀ q : ℝ, 0 < q → q ≤ 1 → ENNReal.ofReal Z + ENNReal.ofReal q * M ≤
      ENNReal.ofReal (Z + q * y + q ^ 2 * C)) : M ≤ ENNReal.ofReal y := by
  have hM : M ≠ ∞ := by
    intro hM
    have h1 := h 1 one_pos le_rfl
    rw [hM, ENNReal.ofReal_one, one_mul, add_top] at h1
    exact absurd h1 (not_le.mpr ENNReal.ofReal_lt_top)
  have hs {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) : M.toReal ≤ y + C * q := by
    have h2 := h q h0 h1
    rw [← ENNReal.ofReal_toReal hM, ← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_add hZ.le
      (by positivity)] at h2
    have h3 : Z + q * M.toReal ≤ max 0 (Z + q * y + q ^ 2 * C) := by
      rw [← ENNReal.ofReal_le_ofReal_iff (le_max_left _ _)]
      exact h2.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    have h4 : 0 ≤ q * M.toReal := by positivity
    refine le_of_mul_le_mul_left ?_ h0
    rcases le_max_iff.mp h3 with h5 | h5
    · linarith
    · linarith
  rw [← ENNReal.ofReal_toReal hM]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε => ?_)
  have hq : 0 < C + 1 := by positivity
  let q : ℝ := min 1 (ε / (C + 1))
  have hq0 : 0 < q := lt_min one_pos (div_pos hε hq)
  refine (hs hq0 (min_le_left _ _)).trans (add_le_add le_rfl ?_)
  calc
    C * q ≤ (C + 1) * (ε / (C + 1)) := mul_le_mul (by simp) (min_le_right _ _) hq0.le hq.le
    _ = ε := mul_div_cancel₀ _ hq.ne'

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
