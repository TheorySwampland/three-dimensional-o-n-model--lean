module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Definition

/-! Small and large predictions at a pendant give a deviation of the prediction at its
lattice spin, research/critical-state/work/moderate.md, section 五. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance

variable {q κ g M L x A m : ℝ}

/-- The loss in the passage from a pendant to its lattice spin. -/
def grip (q : ℝ) : ℝ := 1 / (4 * (1 + q))

theorem grip_pos (hq : 0 < q) : 0 < grip q := by unfold grip; positivity

theorem grip_le (hq : 0 < q) : grip q ≤ 1/4 := by
  rw [grip, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private theorem grip_mul_le {r : ℝ} (hq : 0 < q) (h : M / 4 ≤ q * r) (hr : 0 ≤ r) :
    grip q * M ≤ r := by
  rw [grip, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith

variable (hq : 0 < q) (hM : |M - q * m| ≤ κ * g) (hx : |x - q * A| ≤ κ * g)
  (hg : 8 * (κ * g) ≤ M)
include hq hM hx hg

theorem small_test : (if x < M / 2 then (1:ℝ) else 0) ≤
    if grip q * M ≤ |A - m| then 1 else 0 := by
  rw [abs_le] at hM hx
  by_cases h : x < M / 2
  · have h1 : M / 4 ≤ q * (m - A) := by linarith [hM.1, hM.2, hx.1, hx.2]
    have h2 : q * (m - A) ≤ q * |A - m| :=
      mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) hq.le
    rw [ite_eq_left h, ite_eq_left (grip_mul_le hq (h1.trans h2) (abs_nonneg _))]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

theorem large_test (hL : 2 * M ≤ L) : (if L < x then (1:ℝ) else 0) ≤
    if grip q * L ≤ |A - m| then 1 else 0 := by
  rw [abs_le] at hM hx
  by_cases h : L < x
  · have h1 : L / 4 ≤ q * (A - m) := by linarith [hM.1, hM.2, hx.1, hx.2]
    have h2 : q * (A - m) ≤ q * |A - m| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hq.le
    rw [ite_eq_left h, ite_eq_left (grip_mul_le hq (h1.trans h2) (abs_nonneg _))]
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Variance
end
