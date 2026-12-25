module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Stable
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Mirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The lower bound for the conditional mean along the empty axis at one pendant: it is
odd in the coordinate of the lattice spin along this axis and at least a constant times
this coordinate, uniformly in fields and anisotropies up to one,
research/critical-state/work/moderate.md, section 1, item 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram
open Large.Sign (isometry isometry_apply unit)
open scoped InnerProductSpace

variable {N : ℕ+} {a b : Fin N} {s h : ℝ}

/-- The reading along the empty axis is odd in the coordinate along this axis. -/
theorem leaf_reflect (hab : a ≠ b) (s h : ℝ) (u : Spin N) (ε : ℤˣ) :
    leaf a b s h (fun t => t.val b) (rotateSpin (isometry b ε) u) =
      unit ε * leaf a b s h (fun t => t.val b) u := by
  have hp (t : Spin N) : pull a b s h (rotateSpin (isometry b ε) u)
      (rotateSpin (isometry b ε) t) = pull a b s h u t := by
    have h1 (k : Fin N) (t : Spin N) : (rotateSpin (isometry b ε) t).val k =
        if k = b then unit ε * t.val k else t.val k := isometry_apply ε t.val k
    have h2 : ⟪(rotateSpin (isometry b ε) u).val, (rotateSpin (isometry b ε) t).val⟫_ℝ =
        ⟪u.val, t.val⟫_ℝ := (isometry b ε).inner_map_map _ _
    simp only [pull, planar, h1, h2, hab, ite_false, ite_true, mul_pow, Large.Sign.unit_sq, one_mul]
  have hv (t : Spin N) : (rotateSpin (isometry b ε) t).val b = unit ε * t.val b := by
    have := isometry_apply (a := b) ε t.val b
    rwa [ite_eq_left rfl] at this
  rw [leaf, ← integral_rotate (isometry b ε) fun t => t.val b *
      Real.exp (pull a b s h (rotateSpin (isometry b ε) u) t),
    ← integral_rotate (isometry b ε) fun t => Real.exp (pull a b s h (rotateSpin (isometry b ε) u) t)]
  simp only [hp, hv, mul_assoc, integral_const_mul]
  rw [leaf, mul_div_assoc]

theorem leaf_empty_zero (hab : a ≠ b) (s h : ℝ) {u : Spin N} (hu : u.val b = 0) :
    leaf a b s h (fun t => t.val b) u = 0 := by
  have h1 : rotateSpin (isometry b (-1)) u = u := by
    refine Subtype.ext (PiLp.ext fun k => ?_)
    refine (isometry_apply (a := b) (-1) u.val k).trans ?_
    split_ifs with hk
    · rw [hk, hu, mul_zero]
    · rfl
  have h2 := leaf_reflect hab s h u (-1)
  rw [h1, show unit (-1) = -1 by simp [unit]] at h2
  linarith only [h2]

/-- The constant of the lower bound. -/
def floor (N : ℕ+) : ℝ := Real.exp (-8) / (N : ℕ)

theorem floor_pos (N : ℕ+) : 0 < floor N :=
  div_pos (Real.exp_pos _) (Nat.cast_pos.mpr N.pos)

theorem mul_sub_exp_ge {x : ℝ} (hx : |x| ≤ 1) :
    2 * Real.exp (-2) * x ^ 2 ≤ x * (1 - Real.exp (-(2 * x))) := by
  have h1 := abs_le.mp hx
  rcases le_total 0 x with h0 | h0
  · have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * x)) (Real.exp_pos (-(2 * x))).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    have h3 : Real.exp (-2) ≤ Real.exp (-(2 * x)) := Real.exp_le_exp.mpr (by linarith only [h1.2])
    have h4 := mul_le_mul_of_nonneg_right h3 h0
    have h5 : 2 * Real.exp (-2) * x ≤ 1 - Real.exp (-(2 * x)) := by linarith only [h2, h4]
    have h6 := mul_le_mul_of_nonneg_left h5 h0
    linarith only [h6]
  · have h2 : 1 - Real.exp (-(2 * x)) ≤ 2 * x := by linarith only [Real.add_one_le_exp (-(2 * x))]
    have h3 := mul_le_mul_of_nonpos_left h2 h0
    have h4 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg x)
    linarith only [h3, h5]

/-- The reading along the empty axis is at least a constant times the coordinate. -/
theorem leaf_empty_ge (hab : a ≠ b) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (u : Spin N) :
    floor N * u.val b ^ 2 ≤ u.val b * leaf a b s h (fun t => t.val b) u := by
  let w (t : Spin N) := Real.exp (pull a b s h u t)
  have cw : Continuous w := continuous_weight a b s h u
  have cb := continuous_coordinate b
  have hZ : 0 < ∫ t, w t ∂sphereLaw N := weight_pos a b s h u
  have hd (t : Spin N) := abs_le.mp (abs_pull_sub_le hab hs hh u t)
  have hi (t : Spin N) := abs_le.mp (abs_inner_le_one u t)
  have hlo (t : Spin N) : Real.exp (-3) ≤ w t := Real.exp_le_exp.mpr (by
    have h1 := (hd t).1
    rw [pull_zero] at h1
    linarith only [h1, (hi t).1, hs1, hh1])
  have hup (t : Spin N) : w t ≤ Real.exp 3 := Real.exp_le_exp.mpr (by
    have h1 := (hd t).2
    rw [pull_zero] at h1
    linarith only [h1, (hi t).2, hs1, hh1])
  have hZ1 : ∫ t, w t ∂sphereLaw N ≤ Real.exp 3 := by
    refine (integral_mono (sphere_integrable cw) (integrable_const _) hup).trans_eq ?_
    simp
  have hr (t : Spin N) : w (rotateSpin (isometry b (-1)) t) =
      Real.exp (-(2 * (u.val b * t.val b))) * w t := by
    rw [← Real.exp_add]
    refine congrArg Real.exp ?_
    have h1 (k : Fin N) : (rotateSpin (isometry b (-1)) t).val k =
        if k = b then -t.val k else t.val k := by
      have := isometry_apply (a := b) (-1) t.val k
      rwa [show unit (-1) = -1 by simp [unit], neg_one_mul] at this
    have h2 : ⟪u.val, (rotateSpin (isometry b (-1)) t).val⟫_ℝ =
        ⟪u.val, t.val⟫_ℝ - 2 * (u.val b * t.val b) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, h1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
        ← Finset.add_sum_erase _ (fun k => t.val k * u.val k) (Finset.mem_univ b),
        Finset.sum_congr rfl fun k hk => by rw [ite_eq_right (Finset.mem_erase.mp hk).1]]
      simp only [ite_true]
      ring
    simp only [pull, h2, planar, h1, hab, ite_false, ite_true, neg_sq]
    ring
  have h1 := integral_rotate (isometry b (-1)) fun t => t.val b * w t
  have hv (t : Spin N) : (rotateSpin (isometry b (-1)) t).val b = -t.val b := by
    have := isometry_apply (a := b) (-1) t.val b
    rwa [ite_eq_left rfl, show unit (-1) = -1 by simp [unit], neg_one_mul] at this
  simp only [hr, hv] at h1
  have ce : Continuous fun t : Spin N => Real.exp (-(2 * (u.val b * t.val b))) :=
    (continuous_const.mul (continuous_const.mul cb)).neg.rexp
  have h2 : 2 * (u.val b * ∫ t, t.val b * w t ∂sphereLaw N) =
      ∫ t, u.val b * t.val b * (1 - Real.exp (-(2 * (u.val b * t.val b)))) * w t ∂sphereLaw N := by
    have h3 : 2 * ∫ t, t.val b * w t ∂sphereLaw N =
        ∫ t, (t.val b * w t + -t.val b * (Real.exp (-(2 * (u.val b * t.val b))) * w t))
          ∂sphereLaw N := by
      rw [integral_add (f := fun t => t.val b * w t)
        (g := fun t => -t.val b * (Real.exp (-(2 * (u.val b * t.val b))) * w t))
        (sphere_integrable (cb.mul cw)) (sphere_integrable (cb.neg.mul (ce.mul cw))), h1, two_mul]
    rw [mul_left_comm, h3, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  have h3 : 2 * Real.exp (-2) * u.val b ^ 2 * Real.exp (-3) * (1 / (N : ℕ)) ≤
      2 * (u.val b * ∫ t, t.val b * w t ∂sphereLaw N) := by
    rw [h2, ← integral_coordinate_sq b, ← integral_const_mul]
    refine integral_mono (sphere_integrable (continuous_const.mul (cb.pow 2)))
      (sphere_integrable (((continuous_const.mul cb).mul (continuous_const.sub ce)).mul cw))
      fun t => ?_
    have h4 : |u.val b * t.val b| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_coordinate_le t b)).trans
        (abs_coordinate_le u b)
    have h5 := mul_sub_exp_ge h4
    have h6 := mul_le_mul h5 (hlo t) (Real.exp_pos _).le ((by positivity : (0:ℝ) ≤ _).trans h5)
    refine le_trans (le_of_eq ?_) h6
    change _ * t.val b ^ 2 = _
    ring
  have h4 : Real.exp (-2) * u.val b ^ 2 * Real.exp (-3) * (1 / (N : ℕ)) =
      floor N * u.val b ^ 2 * Real.exp 3 := by
    have : Real.exp (-2) * Real.exp (-3) = Real.exp (-8) * Real.exp 3 := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    rw [floor]
    linear_combination (u.val b ^ 2 * (1 / (N : ℕ))) * this
  have h5 := mul_le_mul_of_nonneg_left hZ1 (mul_nonneg (floor_pos N).le (sq_nonneg (u.val b)))
  change _ ≤ u.val b * ((∫ t, t.val b * w t ∂sphereLaw N) / ∫ t, w t ∂sphereLaw N)
  rw [← mul_div_assoc, le_div_iff₀ hZ]
  linarith only [h3, h4, h5]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
