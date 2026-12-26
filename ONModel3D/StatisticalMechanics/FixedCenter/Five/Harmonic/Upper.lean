module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Statement
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Quadratic

/-! A power bound for a local reading on the dyadic tori. We first extend
the field range using compactness, so that addition and positive rescaling
do not shrink it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic

open Filter MeasureTheory PhaseDiagram
open LeeYang (mean)
open Large.Angle (mean_action)

variable {N : ℕ+} {β q : ℝ} {F G : Spin N → ℝ}

/-- Exponential moment of the sum of the same reading at every site. -/
def moment (β : ℝ) (F : Spin N → ℝ) (s : ℝ) (k : ℕ) : ℝ :=
  mean (Large.action β (dyadicProjection k)) (fun σ => Real.exp (s * ∑ x, F (σ x)))

theorem moment_pos (hF : Continuous F) (β s : ℝ) (k : ℕ) : 0 < moment β F s k := by
  rw [moment, mean_action]
  exact integral_exp_pos (((continuous_finsetSum _ fun x _ =>
    hF.comp (continuous_apply x)).const_mul s).rexp.integrable_of_hasCompactSupport
      (.of_compactSpace _))

theorem moment_zero (β : ℝ) (F : Spin N → ℝ) (k : ℕ) : moment β F 0 k = 1 := by
  simp [moment, mean_action]

/-- One-sided power control, pointwise in the field and eventual in volume. -/
def Upper (β q : ℝ) (F : Spin N → ℝ) : Prop :=
  Continuous F ∧ ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → ∀ᶠ k in atTop,
    moment β F s k ≤ Real.exp (C * s ^ q * Fintype.card (DyadicTorus k))

theorem Upper.congr (h : Upper β q F) (e : ∀ s, F s = G s) : Upper β q G :=
  funext e ▸ h

theorem Upper.of_small (hq : 1 ≤ q) (hF : Continuous F)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ k in atTop,
      moment β F s k ≤ Real.exp (C * s ^ q * Fintype.card (DyadicTorus k))) :
    Upper β q F := by
  let f : C(Spin N, ℝ) := ⟨F, hF⟩
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨hF, C + ‖f‖, by positivity, fun s hs => ?_⟩
  rcases le_total s 1 with hs1 | hs1
  · filter_upwards [hc s hs hs1] with k hk
    exact hk.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg f)) (by positivity))
        (by positivity)))
  filter_upwards with k
  rw [moment]
  refine LayerBridge.Capacity.mean_le (Large.Angle.continuous_action _ _)
    (((continuous_finsetSum _ fun x _ => hF.comp (continuous_apply x)).const_mul _).rexp)
    (fun σ => Real.exp_le_exp.mpr ?_)
  have he : s * ∑ x, F (σ x) ≤ ∑ _x : DyadicTorus k, (C + ‖f‖) * s ^ q := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_comm s]
    exact (mul_le_mul_of_nonneg_right
      (((le_abs_self (F (σ x))).trans (f.norm_coe_le_norm _)).trans
        (le_add_of_nonneg_left hC.le)) hs.le).trans
      (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le hs1 hq) (by positivity))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card _ : ℝ)] at he
  exact he

theorem Upper.log_bound (h : Upper β q F) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ k in atTop,
      Real.log (moment β F s k) ≤ C * s ^ q * Fintype.card (DyadicTorus k) := by
  obtain ⟨hF, C, hC, he⟩ := h
  refine ⟨C, hC, fun s hs _ => ?_⟩
  filter_upwards [he s hs] with k hk
  exact (Real.log_le_iff_le_exp (moment_pos hF _ _ _)).mpr hk

theorem Upper.signed (h : Upper β q F) (h' : Upper β q (fun s => -F s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, |s| ≤ 1 → ∀ᶠ k in atTop,
      Real.log (moment β F s k) ≤ C * |s| ^ q * Fintype.card (DyadicTorus k) := by
  obtain ⟨C, hC, hc⟩ := h.log_bound
  obtain ⟨D, hD, hd⟩ := h'.log_bound
  refine ⟨C + D, by positivity, fun s hs => ?_⟩
  rcases lt_trichotomy 0 s with hp | rfl | hn
  · rw [abs_of_pos hp] at hs ⊢
    filter_upwards [hc s hp hs] with k hk
    exact hk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hD.le) (by positivity)) (by positivity))
  · filter_upwards with k
    rw [moment_zero, Real.log_one]
    positivity
  · rw [abs_of_neg hn] at hs ⊢
    filter_upwards [hd (-s) (neg_pos.mpr hn) hs] with k hk
    have he : moment β (fun t => -F t) (-s) k = moment β F s k := by
      simp [moment, Finset.sum_neg_distrib]
    rw [he] at hk
    exact hk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC.le) (Real.rpow_nonneg (neg_nonneg.mpr hn.le) _)) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic
end
