module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Fourth
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Boost

/-! The integral with the additional weight of the third colour at a small angle. It
contains the curvatures of the rotated plane and, with the additional rate, of the
plane perpendicular to the field -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {α : E → ℝ}

/-- The curvature of the rotated plane and a share of the perpendicular one. -/
def stiff (a b c : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (δ : ℝ) (α : E → ℝ) : ℝ :=
  curvature u v J a b (energy a u v J h 0) α + δ * curvature u v J b c (energy a u v J h 0) α

/-- The partition function in a field along the first axis. -/
def total (a : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) : ℝ :=
  partition (energy a u v J h 0)

theorem total_pos : 0 < total a u v J h :=
  LeeYang.partition_pos (FixedCenter.Large.Plane.continuous_energy continuous_const)

theorem visible_field {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Visible hbc (projection (I := I) h a) := fun σ x => by
  simp only [projection, place_other hbc σ x _ a hab hac]

theorem energy_perp : energy (N := N) b u v J 0 (projection h a) = energy a u v J h 0 := by
  funext σ
  simp [FixedCenter.Large.Plane.energy, projection]

theorem curvature_field_nonneg {U : (I → Spin N) → ℝ} (hab : a ≠ b) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) (hU : Visible hab U) (hc : Continuous U) (t : E → ℝ) :
    0 ≤ curvature u v J a b (energy a u v J h U) t := by
  have hz := LeeYang.partition_pos (N := N) (H := energy a u v J h U)
    (FixedCenter.Large.Plane.continuous_energy hc)
  rw [← mean_curvature_field hab hU hc]
  exact div_nonneg (integral_nonneg fun σ => mul_nonneg (localCurvature_nonneg hJ hh t σ)
    (Real.exp_pos _).le) hz.le

theorem stiff_nonneg (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) {δ : ℝ} (h0 : 0 ≤ δ) (α : E → ℝ) : 0 ≤ stiff a b c u v J h δ α := by
  have h1 := curvature_field_nonneg (u := u) (v := v) (U := 0) hab hJ hh (fun _ _ => rfl)
    continuous_const α
  have h2 := curvature_field_nonneg (u := u) (v := v) (h := 0) hbc hJ (fun _ => le_rfl)
    (visible_field (h := h) hab hac hbc) (continuous_projection h a) α
  rw [energy_perp] at h2
  exact add_nonneg h1 (mul_nonneg h0 h2)

/-- The curvatures are at most the total coupling on the support of the table. -/
theorem stiff_le (hab : a ≠ b) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e) {S : Finset E}
    (h0 : ∀ e, e ∉ S → α e = 0) (h1 : ∀ e, |α e| ≤ 1) {K V : ℝ} (hK : 0 ≤ K)
    (hJK : ∀ e ∈ S, J e ≤ K) (hS : (S.card : ℝ) ≤ V) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    stiff a b c u v J h δ α ≤ 2 * (K * V) := by
  have hc : ∑ e, J e * α e ^ 2 ≤ K * V := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun e _ he => by simp [h0 e he]]
    calc
      _ ≤ ∑ _e ∈ S, K := Finset.sum_le_sum fun e he => by
        have : α e ^ 2 ≤ 1 := by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (h1 e)
        exact (mul_le_of_le_one_right (hJ e) this).trans (hJK e he)
      _ = K * S.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hS hK
  have hH : Continuous (energy (N := N) a u v J h 0) :=
    FixedCenter.Large.Plane.continuous_energy continuous_const
  have h2 := (curvature_le_cost (u := u) (v := v) hH hJ hab α).trans hc
  have h3 := (curvature_le_cost (u := u) (v := v) hH hJ hbc α).trans hc
  have h4 : 0 ≤ K * V := mul_nonneg hK ((Nat.cast_nonneg _).trans hS)
  have h5 : δ * curvature u v J b c (energy a u v J h 0) α ≤ K * V :=
    (mul_le_mul_of_nonneg_left h3 hδ0).trans (mul_le_of_le_one_left h4 hδ1)
  rw [stiff]
  linarith

variable [DecidableEq I]

theorem base_le_bright (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) {δ : ℝ} (h0 : 0 < δ) (α : E → ℝ) :
    base (N := N) a b c u v J h ≤ bright a b c u v J h δ α := by
  refine lintegral_mono fun σ => mul_le_mul' le_rfl (mul_le_mul' ?_ (planePart_mono hJ hh α σ))
  refine soup_mono (fun l => ?_) le_rfl 0
  exact le_mul_of_one_le_right' (ENNReal.one_le_ofReal.mpr (one_le_bonus h0 _))

theorem bright_ne_top (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) {δ : ℝ} (h0 : 0 < δ) (α : E → ℝ) :
    bright (N := N) a b c u v J h δ α ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bright_le (S := Finset.univ) (φ := 0) hab hac hbc hJ hh
    h0 fun e he => absurd (Finset.mem_univ e) he)

/-- The small-angle bound. -/
theorem bright_lower (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) {S : Finset E} (h0 : ∀ e, e ∉ S → α e = 0) (h1 : ∀ e, |α e| ≤ 1)
    {K V : ℝ} (hK : 0 ≤ K) (hJK : ∀ e ∈ S, J e ≤ K) (hV : 1 ≤ V) (hS : (S.card : ℝ) ≤ V)
    {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    ENNReal.ofReal (total (N := N) a u v J h * (1 + (r ^ 2 / 2 * stiff a b c u v J h δ α -
      4 * δ ^ 3 * r ^ 4 * (24 * V ^ 4 * Real.exp (2 * K))))) ≤
        bright a b c u v J h δ (fun e => r * α e) := by
  let Z := total (N := N) a u v J h
  let Y := 24 * V ^ 4 * Real.exp (2 * K)
  have hZ : 0 < Z := total_pos
  have hY : 0 ≤ Y := by positivity
  let κ (l : Ring I E) : ℝ≥0∞ := plain u v J h l *
    ENNReal.ofReal (δ * (r * flux α l) ^ 2 - 4 * δ ^ 3 * (r * flux α l) ^ 4)
  have hκ : plain u v J h + κ ≤ third u v J h δ fun e => r * α e := by
    intro l
    simp only [Pi.add_apply, κ, third, flux_smul]
    refine le_trans (le_of_eq ?_) (mul_le_mul' (le_refl (plain u v J h l))
      ((ENNReal.ofReal_le_ofReal (max_le (one_le_bonus hδ _) (sq_le_bonus hδ (r * flux α l))))))
    have hm (x : ℝ) : ENNReal.ofReal (max 1 (1 + x)) = 1 + ENNReal.ofReal x := by
      by_cases hx : 0 ≤ x
      · rw [max_eq_right (by linarith), ENNReal.ofReal_add zero_le_one hx, ENNReal.ofReal_one]
      · have hx' := (not_le.mp hx).le
        rw [max_eq_left (by linarith), ENNReal.ofReal_of_nonpos hx', ENNReal.ofReal_one, add_zero]
    rw [hm, mul_add, mul_one]
  have h2 : ENNReal.ofReal (δ * r ^ 2) * mark a b c u v J h (powered u v J h α 2) ≤
      mark a b c u v J h κ + ENNReal.ofReal (4 * δ ^ 3 * r ^ 4) *
        mark a b c u v J h (powered u v J h α 4) := by
    rw [← mark_const_mul, ← mark_const_mul, ← mark_add]
    refine mark_mono fun l => ?_
    simp only [Pi.add_apply, κ, powered]
    have e1 : ENNReal.ofReal (δ * r ^ 2) * (plain u v J h l * ENNReal.ofReal (flux α l ^ 2)) =
        plain u v J h l * ENNReal.ofReal (δ * (r * flux α l) ^ 2) := by
      rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
      ring_nf
    have e2 : ENNReal.ofReal (4 * δ ^ 3 * r ^ 4) * (plain u v J h l * ENNReal.ofReal (flux α l ^ 4)) =
        plain u v J h l * ENNReal.ofReal (4 * δ ^ 3 * (r * flux α l) ^ 4) := by
      rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
      ring_nf
    rw [e1, e2, ← mul_add]
    refine mul_le_mul' le_rfl (le_trans (le_of_eq ?_) ENNReal.ofReal_add_le)
    rw [sub_add_cancel]
  have h3 : ENNReal.ofReal (Z * (1 + r ^ 2 * curvature u v J a b (energy a u v J h 0) α / 2)) ≤
      colour (N := N) a b c u v J J h (fun e => r * α e) (plain u v J h) := by
    have he : excess (N := N) (I := I) a b c u v J J J = 0 := funext fun σ => excess_self hab σ
    rw [colour_spun hab hac hbc hJ hh hJ hh, he]
    have h4 := curvature_le_spun (u := u) (v := v) (U := 0) hab hJ hh (fun _ _ => rfl)
      continuous_const fun e => r * α e
    rw [curvature_smul] at h4
    exact ENNReal.ofReal_le_ofReal h4
  have h4 := perp_le_mark hab hac hbc hJ hh (N := N) (u := u) (v := v) α
  have h5 := mark_fourth_le hab hac hbc hJ hh (N := N) (u := u) (v := v) h0 h1 hK hJK hV hS
  rw [base_eq hab hac hbc hJ hh, ← ENNReal.ofReal_mul hY] at h5
  have h6 : ENNReal.ofReal (Z * (1 + r ^ 2 / 2 * stiff a b c u v J h δ α)) ≤
      bright a b c u v J h δ (fun e => r * α e) + ENNReal.ofReal (4 * δ ^ 3 * r ^ 4 * (Y * Z)) := by
    have e1 : Z * (1 + r ^ 2 / 2 * stiff a b c u v J h δ α) =
        Z * (1 + r ^ 2 * curvature u v J a b (energy a u v J h 0) α / 2) +
          δ * r ^ 2 * (Z * (curvature u v J b c (energy a u v J h 0) α / 2)) := by
      rw [stiff]
      ring
    rw [e1]
    refine ENNReal.ofReal_add_le.trans ?_
    rw [ENNReal.ofReal_mul (show 0 ≤ δ * r ^ 2 by positivity),
      ENNReal.ofReal_mul (show 0 ≤ 4 * δ ^ 3 * r ^ 4 by positivity)]
    calc
      _ ≤ colour (N := N) a b c u v J J h (fun e => r * α e) (plain u v J h) +
          (mark a b c u v J h κ + ENNReal.ofReal (4 * δ ^ 3 * r ^ 4) * ENNReal.ofReal (Y * Z)) :=
        add_le_add h3 (((mul_le_mul' le_rfl h4).trans h2).trans
          (add_le_add le_rfl (mul_le_mul' le_rfl h5)))
      _ ≤ _ := by
        rw [← add_assoc]
        exact add_le_add (add_mark_le hJ hh hκ) le_rfl
  have e2 : Z * (1 + (r ^ 2 / 2 * stiff a b c u v J h δ α - 4 * δ ^ 3 * r ^ 4 * Y)) =
      Z * (1 + r ^ 2 / 2 * stiff a b c u v J h δ α) - 4 * δ ^ 3 * r ^ 4 * (Y * Z) := by ring
  change ENNReal.ofReal (Z * (1 + (r ^ 2 / 2 * stiff a b c u v J h δ α - 4 * δ ^ 3 * r ^ 4 * Y))) ≤ _
  rw [e2, ENNReal.ofReal_sub _ (by positivity)]
  exact tsub_le_iff_right.mpr h6

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
