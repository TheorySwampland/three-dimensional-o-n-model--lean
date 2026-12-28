module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.HalfInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real inversion of the unit diamond

For timelike data in the past we compose with time reversal. This
places both timelike partners in the same strict future region.
The spacelike branch is separated from every point of the diamond.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion

open Critical.Reconstruction QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.OsterwalderSchraderAxiom
open UniqueCFT.Diamond (minkowski)
open scoped Topology ContDiff

def plane (x : Point 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i => x i.succ)

def region : Set (Point 2) := {x | |x 0| + ‖plane x‖ < 1}

def future : Set (Point 2) := {x | 1 + ‖plane x‖ < x 0}

theorem interval (x : Point 2) : minkowski x x = |x 0| ^ 2 - ‖plane x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [minkowski, plane, Fin.sum_univ_two, Real.norm_eq_abs]
  ring

theorem spacelike_of_far {x : Point 2} (hx : 1 + |x 0| < ‖plane x‖) : x ∈ exterior region := by
  intro y hy
  change |y 0| + ‖plane y‖ < 1 at hy
  have hd : ‖plane x‖ - ‖plane y‖ ≤ ‖plane (y - x)‖ := by
    rw [show plane (y - x) = plane y - plane x by rfl, norm_sub_rev]
    exact norm_sub_norm_le _ _
  have ht : |(y - x) 0| < ‖plane (y - x)‖ := by
    rw [Pi.sub_apply]
    exact (abs_sub _ _).trans_lt (by linarith)
  have hq := sub_neg.mpr ((sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr ht)
  rw [← interval] at hq
  have hs (z : Point 2) : square z = -minkowski z z := by
    simp [square, metric, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_succ, minkowski]
    ring
  rw [Spacelike, hs]
  exact neg_pos.mpr hq

def turn (past : Bool) : Mirror :=
  if past then ContinuousLinearEquiv.refl ℝ _ else timeMirror

def point (past : Bool) (x : Point 2) : Point 2 :=
  (-minkowski x x)⁻¹ • turn past x

theorem turn_twice (past : Bool) (x : Point 2) : turn past (turn past x) = x := by
  cases past
  · exact timeMirror_involutive x
  · rfl

theorem turn_plane (past : Bool) (x : Point 2) : plane (turn past x) = plane x := by
  cases past
  · ext i
    simp [plane, turn, timeMirror_apply, timeReflection]
  · rfl

theorem turn_time (past : Bool) (x : Point 2) : |turn past x 0| = |x 0| := by
  cases past
  · simp [turn, timeMirror_apply, timeReflection]
  · rfl

theorem point_interval (past : Bool) (x : Point 2) :
    minkowski (point past x) (point past x) = (minkowski x x)⁻¹ := by
  have h : minkowski (turn past x) (turn past x) = minkowski x x := by
    rw [interval, turn_time, turn_plane, ← interval]
  rw [point, UniqueCFT.Diamond.minkowski_diag_smul, h, inv_neg, neg_sq, sq]
  by_cases hx : minkowski x x = 0
  · simp [hx]
  · exact inv_mul_cancel_right₀ hx _

theorem twice (past : Bool) {x : Point 2} (h : minkowski x x ≠ 0) :
    point past (point past x) = x := by
  rw [point, point_interval, point, map_smul, turn_twice, ← inv_neg,
    inv_smul_smul₀ (inv_ne_zero (neg_ne_zero.mpr h))]

private theorem size (past : Bool) (x : Point 2) :
    |point past x 0| = |minkowski x x|⁻¹ * |x 0| ∧
      ‖plane (point past x)‖ = |minkowski x x|⁻¹ * ‖plane x‖ := by
  constructor
  · rw [point, Pi.smul_apply, smul_eq_mul, abs_mul, turn_time, abs_inv, abs_neg]
  · have h (c : ℝ) (y : Point 2) : plane (c • y) = c • plane y := rfl
    rw [point, h, norm_smul, turn_plane, Real.norm_eq_abs, abs_inv, abs_neg]

variable {x : Point 2}

theorem spacelike (hx : x ∈ region) (hm : minkowski x x < 0) :
    point false x ∈ exterior region := by
  apply spacelike_of_far
  rw [(size false x).1, (size false x).2, ← lt_sub_iff_add_lt, ← mul_sub,
    lt_inv_mul_iff₀ (abs_pos.mpr hm.ne), mul_one, abs_of_neg hm]
  rw [interval] at hm ⊢
  have hh := (sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (sub_neg.mp hm)
  exact (show -(|x 0| ^ 2 - ‖plane x‖ ^ 2) =
    (‖plane x‖ - |x 0|) * (|x 0| + ‖plane x‖) by ring).trans_lt
    (mul_lt_of_lt_one_right (sub_pos.mpr hh) hx)

private theorem beyond (past : Bool) (hx : x ∈ region) (hm : 0 < minkowski x x)
    (ht : turn past x 0 < 0) : point past x ∈ future := by
  have hp : 0 < point past x 0 := mul_pos_of_neg_of_neg
    (show (-minkowski x x)⁻¹ < 0 by simpa using hm) ht
  change 1 + ‖plane (point past x)‖ < point past x 0
  rw [← abs_of_pos hp, (size past x).1, (size past x).2, ← lt_sub_iff_add_lt, ← mul_sub,
    lt_inv_mul_iff₀ (abs_pos.mpr hm.ne'), mul_one, abs_of_pos hm]
  rw [interval] at hm ⊢
  have hh := (sq_lt_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (sub_pos.mp hm)
  rw [sq_sub_sq]
  exact mul_lt_of_lt_one_left (sub_pos.mpr hh) hx

theorem positive (hx : x ∈ region) (hm : 0 < minkowski x x) (ht : 0 < x 0) :
    point false x ∈ future := by
  refine beyond false hx hm ?_
  simpa [turn, timeMirror_apply, timeReflection] using ht

theorem negative (hx : x ∈ region) (hm : 0 < minkowski x x) (ht : x 0 < 0) :
    point true x ∈ future :=
  beyond true hx hm ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion
end
