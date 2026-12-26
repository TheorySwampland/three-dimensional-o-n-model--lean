module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Projection

/-! Every sufficiently small interval around a prescribed radius contains
the readings from a ball of comparable radius within the transverse unit ball.
Its readings are also bounded away from zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open MeasureTheory Metric Set

variable {ι : Type} [Fintype ι] {S : Finset ι}

private theorem selected_lipschitz (hS : S.card = 4) {x y : EuclideanSpace ℝ ι}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |selected S x - selected S y| ≤ 8 * ‖x-y‖ := by
  rw [selected, selected, ← Finset.sum_sub_distrib]
  have h (i : ι) : |x i ^ 2 - y i ^ 2| ≤ 2 * ‖x-y‖ := by
    have h₁ : |x i| ≤ 1 := (PiLp.norm_apply_le x i).trans hx
    have h₂ : |y i| ≤ 1 := (PiLp.norm_apply_le y i).trans hy
    have h₃ : |x i - y i| ≤ ‖x - y‖ := PiLp.norm_apply_le (x-y) i
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) h₃ (abs_nonneg _) (by norm_num)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq ?_)
  rw [Finset.sum_const, hS, nsmul_eq_mul]
  norm_num
  ring

private theorem selected_point (hS : S.card = 4) {t : ℝ} (ht : 0 ≤ t) :
    ∃ x : EuclideanSpace ℝ ι, selected S x = t ∧ ‖x‖ ^ 2 = t := by
  classical
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  refine ⟨EuclideanSpace.single i (√t), ?_, ?_⟩
  · rw [selected, Finset.sum_eq_single_of_mem i hi]
    · simp [EuclideanSpace.single, Real.sq_sqrt ht]
    · intro j _ hji
      simp [EuclideanSpace.single, hji]
  · simp [EuclideanSpace.single, Real.sq_sqrt ht]

private theorem contains_ball (hS : S.card = 4) {u r : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ x : EuclideanSpace ℝ ι, closedBall x (r / 128) ⊆
      selected S ⁻¹' {y | r / 8 ≤ y ∧ |y-u| ≤ r} ∩ closedBall 0 1 := by
  let t := (1-r/2)*u + r/4
  have h₁ : r/4 ≤ t := le_add_of_nonneg_left (mul_nonneg (by linarith) hu.1)
  have h₂ : t ≤ 1-r/4 := by
    unfold t
    linarith [mul_le_of_le_one_right (show 0 ≤ 1-r/2 by linarith) hu.2]
  have h₃ : |t-u| ≤ r/4 := by
    rw [abs_le]
    unfold t
    constructor <;> nlinarith [hu.1, hu.2]
  obtain ⟨x, hx, hx'⟩ := selected_point hS (show 0 ≤ t by linarith)
  have hn : ‖x‖ ≤ 1-r/128 := by nlinarith
  refine ⟨x, fun y hy => ?_⟩
  have hdist : ‖y-x‖ ≤ r/128 := by simpa [mem_closedBall, dist_eq_norm] using hy
  have hy' : ‖y‖ ≤ 1 := by linarith [norm_le_norm_sub_add y x]
  have he := selected_lipschitz hS hy' (show ‖x‖ ≤ 1 by linarith)
  rw [hx, abs_le] at he
  rw [abs_le] at h₃
  refine ⟨⟨?_, abs_le.mpr ⟨?_, ?_⟩⟩, by simpa [mem_closedBall] using hy'⟩ <;> linarith

theorem selected_volume_ge (hS : S.card = 4) {u r : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hr : 0 < r) (hr' : r ≤ 1) :
    (r / 128) ^ Fintype.card ι * volume.real (closedBall (0 : EuclideanSpace ℝ ι) 1) ≤
      volume.real (selected S ⁻¹' {y | r / 8 ≤ y ∧ |y-u| ≤ r} ∩ closedBall 0 1) := by
  obtain ⟨x, hx⟩ := contains_ball hS hu hr hr'
  have h := measureReal_mono (μ := volume) hx
    ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne
  rwa [Measure.addHaar_real_closedBall' volume x (by positivity), finrank_euclideanSpace] at h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
