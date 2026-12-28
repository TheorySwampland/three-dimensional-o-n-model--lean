module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Continuation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Null coordinates within the unit diamond

The endpoints of the radial interval determine the region. Their two
products with the distances to the tips are positive on the diamond.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

open Critical QFTInfra.Foundation Inversion
open UniqueCFT.Diamond (minkowski)
open scoped Real Topology

def left (x : Point 2) := x 0 - ‖plane x‖
def right (x : Point 2) := x 0 + ‖plane x‖
def plus (x : Point 2) := 1 + minkowski x x + 2 * x 0
def minus (x : Point 2) := 1 + minkowski x x - 2 * x 0
def center (x : Point 2) := 1 - minkowski x x

theorem plane_continuous : Continuous plane :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply i.succ)

theorem region_open : IsOpen region :=
  isOpen_lt ((continuous_apply 0).abs.add plane_continuous.norm) continuous_const

theorem region_nhds : region ∈ 𝓝 (0 : Point 2) := by
  apply region_open.mem_nhds
  have he : plane 0 = 0 := rfl
  change |(0 : Point 2) 0| + ‖plane 0‖ < 1
  simp [he]

variable {x y : Point 2}

theorem region_iff : x ∈ region ↔ -1 < left x ∧ right x < 1 := by
  change |x 0| + ‖plane x‖ < 1 ↔ _
  rw [← lt_sub_iff_add_lt, abs_lt, left, right]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem left_le_right (x : Point 2) : left x ≤ right x := by
  unfold left right
  linarith [norm_nonneg (plane x)]

theorem left_small (hx : x ∈ region) : |left x| < 1 :=
  abs_lt.mpr ⟨(region_iff.mp hx).1, (left_le_right x).trans_lt (region_iff.mp hx).2⟩

theorem right_small (hx : x ∈ region) : |right x| < 1 :=
  abs_lt.mpr ⟨(region_iff.mp hx).1.trans_le (left_le_right x), (region_iff.mp hx).2⟩

theorem norm_small (hx : x ∈ region) : x ∈ Metric.closedBall 0 1 := by
  change |x 0| + ‖plane x‖ < 1 at hx
  have h1 : ‖plane x‖ ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [plane, Fin.sum_univ_two, Real.norm_eq_abs]
  have h2 : ‖plane x‖ ^ 2 < 1 := by
    nlinarith only [hx, abs_nonneg (x 0), norm_nonneg (plane x)]
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |x 0| ≤ 1
    linarith [norm_nonneg (plane x)]
  · change |x 1| ≤ 1
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs]; nlinarith [sq_nonneg (x 2)])
  · change |x 2| ≤ 1
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs]; nlinarith [sq_nonneg (x 1)])

theorem interval_factor (x : Point 2) : minkowski x x = left x * right x := by
  rw [interval, sq_abs, left, right]
  ring

theorem plus_eq (x : Point 2) : plus x = (1 + left x) * (1 + right x) := by
  rw [plus, interval_factor, left, right]
  ring

theorem minus_eq (x : Point 2) : minus x = (1 - left x) * (1 - right x) := by
  rw [minus, interval_factor, left, right]
  ring

theorem plus_pos (hx : x ∈ region) : 0 < plus x := by
  rw [plus_eq]
  exact mul_pos (neg_lt_iff_pos_add'.mp (abs_lt.mp (left_small hx)).1)
    (neg_lt_iff_pos_add'.mp (abs_lt.mp (right_small hx)).1)

theorem minus_pos (hx : x ∈ region) : 0 < minus x := by
  rw [minus_eq]
  exact mul_pos (sub_pos.mpr (abs_lt.mp (left_small hx)).2)
    (sub_pos.mpr (abs_lt.mp (right_small hx)).2)

theorem center_large (hx : x ∈ region) : 2 * ‖plane x‖ < center x := by
  have ht := mul_pos (neg_lt_iff_pos_add.mp (abs_lt.mp (left_small hx)).1)
    (sub_pos.mpr (abs_lt.mp (right_small hx)).2)
  rw [center, interval_factor, left, right]
  unfold left right at ht
  linarith

theorem cone_order (hm : 0 < minkowski (x-y) (x-y)) (ht : x 0 < y 0) :
    left x < left y ∧ right x < right y := by
  rw [interval, sub_pos, Pi.sub_apply, abs_sub_comm, abs_of_pos (sub_pos.mpr ht)] at hm
  have hr := (sq_lt_sq₀ (norm_nonneg _) (sub_pos.mpr ht).le).mp hm
  change ‖plane x - plane y‖ < y 0 - x 0 at hr
  have h₁ := norm_sub_norm_le (plane x) (plane y)
  have h₂ := norm_sub_norm_le (plane y) (plane x)
  rw [norm_sub_rev] at h₂
  unfold left right
  constructor <;> linarith

theorem plus_lt (hx : x ∈ region) (hl : left x < left y) (hr : right x < right y) :
    plus x < plus y := by
  rw [plus_eq, plus_eq]
  have h₁ := neg_lt_iff_pos_add.mp (abs_lt.mp (left_small hx)).1
  have h₂ := neg_lt_iff_pos_add.mp (abs_lt.mp (right_small hx)).1
  exact lt_trans (mul_lt_mul_of_pos_right (show 1 + left x < 1 + left y by linarith) (by linarith))
    (mul_lt_mul_of_pos_left (by linarith) (by linarith))

theorem minus_lt (hy : y ∈ region) (hl : left x < left y) (hr : right x < right y) :
    minus y < minus x := by
  rw [minus_eq, minus_eq]
  have h₁ := (abs_lt.mp (left_small hy)).2
  have h₂ := (abs_lt.mp (right_small hy)).2
  exact lt_trans (mul_lt_mul_of_pos_right (show 1 - left y < 1 - left x by linarith) (by linarith))
    (mul_lt_mul_of_pos_left (by linarith) (by linarith))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
end
