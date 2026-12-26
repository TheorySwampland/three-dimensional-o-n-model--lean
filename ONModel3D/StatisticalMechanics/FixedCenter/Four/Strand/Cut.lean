module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Order
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Comparison

/-! A deterministic split of the merged multiplicities. On the main
region the ratio of the two counts is at most one quarter. Elsewhere
one of the two exponential tests absorbs the bad contribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand

open PhaseDiagram Finset
open Five.Angular (Flow atom Z)
open Arrow (total net law avg mean slope scale cov part joint)
open Merge (charge flux half Orientation)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {k c : E} {n : E → ℕ}

private theorem high_count {r x : ℝ} (hx : 16*r ≤ x) :
    x ≤ 4 * Real.exp (-4*r) * Real.exp (1/2*x) := by
  rw [mul_assoc, ← Real.exp_add]
  have hi := Real.exp_le_exp.mpr (show x/4 ≤ -4*r + 1/2*x by linarith only [hx])
  linarith only [Real.add_one_le_exp (x/4), hi]

private theorem low_count {r y : ℝ} (hr : 0 ≤ r) (hy : y ≤ r^2/4) :
    16*r ≤ 16*r * Real.exp (r^2/4) * Real.exp (-1*y) := by
  rw [mul_assoc, ← Real.exp_add]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith only [hy]))

private theorem split_counts {r x y B X Y : ℝ}
    (hr : 256 ≤ r) (hB : 0 ≤ B) (hX : 0 ≤ X) (he : x * X = y * Y) (hY : Y ≤ B * x) :
    Y ≤ 1/4 * X + 4 * Real.exp (-4*r) * (B * Real.exp (1/2*x)) +
      16*r * Real.exp (r^2/4) * (B * Real.exp (-1*y)) := by
  have hr₀ : 0 < r := lt_of_lt_of_le (by norm_num) hr
  by_cases hx : 16*r ≤ x
  · refine (hY.trans (mul_le_mul_of_nonneg_left (high_count hx) hB)).trans ?_
    exact (le_of_eq (show B * (4 * Real.exp (-4*r) * Real.exp (1/2*x)) =
      4 * Real.exp (-4*r) * (B * Real.exp (1/2*x)) by ring)).trans
        ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  by_cases hy : y ≤ r^2/4
  · refine (hY.trans (mul_le_mul_of_nonneg_left ((not_le.mp hx).le.trans (low_count hr₀.le hy))
      hB)).trans ?_
    exact (le_of_eq (show B * (16*r * Real.exp (r^2/4) * Real.exp (-1*y)) =
      16*r * Real.exp (r^2/4) * (B * Real.exp (-1*y)) by ring)).trans
        (le_add_of_nonneg_left (by positivity))
  have hy₀ : 0 < y := lt_trans (by positivity) (not_le.mp hy)
  have hxy : x ≤ y * (1/4) := by nlinarith only [hx, hy, mul_le_mul_of_nonneg_right hr hr₀.le]
  refine le_trans ?_ ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (by positivity)))
  rw [← mul_le_mul_iff_right₀ hy₀, ← he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hxy hX

theorem Link.part_cut (h : Link u v k c) (hoff : ∀ e, u e ≠ v e)
    (hJ : ∀ e, 0 ≤ J e) (t : E → ℝ) (hr : 256 ≤ Real.sqrt (J c)) (n : E → ℕ) :
    part u v J t n c ≤ 1/4 * part u v J t n k +
      4 * Real.exp (-4*Real.sqrt (J c)) * (joint u v J t n * Real.exp (1/2*n k)) +
      16*Real.sqrt (J c) * Real.exp (J c/4) * (joint u v J t n * Real.exp (-1*n c)) := by
  simpa only [Real.sq_sqrt (hJ c)] using
    split_counts hr (Arrow.joint_nonneg u v hJ t n) (Arrow.part_nonneg u v hJ t n k)
      (h.part_mul hoff J t n) (h.part_le hoff hJ t n)

/-- Numerical separation needed simultaneously in the two regimes. -/
theorem separation {a b : ℝ} (hb : (512:ℝ)^4 ≤ b) (ha : a ≤ b ^ (1/4:ℝ)) :
    (512:ℝ)^2 ≤ Real.sqrt b ∧ 512*a ≤ Real.sqrt b := by
  have hb₀ : 0 < b := lt_of_lt_of_le (by norm_num) hb
  have hl : (512:ℝ)^2 ≤ Real.sqrt b := by
    rw [Real.le_sqrt (by positivity) hb₀.le, ← pow_mul]
    exact hb
  refine ⟨hl,?_⟩
  have ht : b ^ (1/4:ℝ) = Real.sqrt (Real.sqrt b) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hb₀.le]
    norm_num
  rw [ht] at ha
  have hq : 512 ≤ Real.sqrt (Real.sqrt b) :=
    (Real.le_sqrt (by norm_num) (Real.sqrt_nonneg b)).mpr hl
  exact (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 512)).trans
    ((mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (Real.sqrt_nonneg _)))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand
end
