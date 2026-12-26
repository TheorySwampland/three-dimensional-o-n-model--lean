module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Source

/-! The longitudinal derivative of the mixed covariance coincides with
a single positive-charge derivative by global rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

open LeeYang
open ExternalField.Decay (continuous_coord)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)

theorem axial_deficit (b : V → ℝ) (x : V) (t : ℝ) :
    axial A (t • b) b x - A.m (t • b) x * mean (A.action (t • b)) (projection b A.i) =
      row A b x t - loss A b x t := by
  have h := (mean_ray_deriv A (continuous_coord x A.i) b t).unique (m_deriv A b x t)
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  exact h

theorem curve_leg (b : V → ℝ) (x : V) (t : ℝ) :
    curve (A.action (t • b)) A.j (load A b) (leg A.i A.j x) = loss A b x t := by
  rw [curve, load_value, leg_value, load_leg_value]
  linarith only [axial_deficit A b x t]

theorem curve_mate (b : V → ℝ) (x : V) (t : ℝ) :
    curve (A.action (t • b)) A.j (load A b) (mate A.i A.j x) =
      2 * row A b x t - loss A b x t := by
  rw [curve, load_value, mate_value, load_mate_value]
  linarith only [axial_deficit A b x t]

theorem mixed_slope (b : V → ℝ) (x y : V) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => mixed A (s • b) x y)
      (cubic (A.action (t • b)) A.j (leg A.i A.j x) (mate A.i A.j y) (load A b)) t := by
  refine (mixed_deriv A b x y t).congr_deriv ?_
  rw [cubic, load_pair_value A b x y ht, leg_value, mate_value, load_value, leg_mate_value,
    load_leg_value, load_mate_value]
  have h : A.m (t • b) x * row A b y t = A.m (t • b) y * row A b x t := by
    rw [m_row, m_row]
    ring
  unfold covariance axial Frame.m
  unfold Frame.m at h
  linarith only [h]

theorem mixed_deriv_sq {b : V → ℝ} (hb : ∀ x, 0 ≤ b x) (x y : V) {t : ℝ} (ht : 0 < t) :
    (deriv (fun s : ℝ => mixed A (s • b) x y) t)^2 ≤
      4 * mixed A (t • b) x y * loss A b x t * (2 * A.source b y) := by
  have : Nonempty V := ⟨x⟩
  have h := cubic_sq (admits A (t • b)) (leg_causal A.ij x) (mate_causal A.ij y) (load_causal A hb)
  rw [mixed_curve, curve_leg, curve_mate] at h
  rw [(mixed_slope A b x y ht).deriv]
  refine h.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg (by norm_num) (mixed_nonneg A _ _ _)) (loss_nonneg A hb x t)))
  linarith only [row_le_source A hb y ht.le, loss_nonneg A hb y t]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
