module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two boundary layers of an actual finite interval have uniformly
bounded cost. Both disappear as the margins of an inner visit diverge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

open Selection.Speed Filter Real
open scoped Topology

def boundary (ν L R t : ℝ) : ℝ := exp (-ν * min (t - L) (R - t))

def sigma (β ν L R t : ℝ) : ℝ := error β t + boundary ν L R t

def squares (f : ℝ → ℝ) (p r : ℕ) : ℝ := ∑ j ∈ Finset.Ico p r, f j ^ 2

variable {ν β L R : ℝ} {p r : ℕ}

theorem sigma_pos (β ν L R t : ℝ) : 0 < sigma β ν L R t :=
  add_pos (error_pos _ _) (exp_pos _)

theorem squares_nonneg (f : ℝ → ℝ) (p r : ℕ) : 0 ≤ squares f p r :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem summable_error_sq (hβ : 0 < β) : Summable (fun n : ℕ => error β n ^ 2) := by
  simpa only [Real.rpow_two, time, one_mul, zero_add] using summable_error 0 one_pos hβ two_pos

theorem boundary_le_one (hν : 0 ≤ ν) {t : ℝ} (hL : L ≤ t) (hR : t ≤ R) :
    boundary ν L R t ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν)
    (le_min (sub_nonneg.mpr hL) (sub_nonneg.mpr hR)))

private theorem boundary_le (ν L R t : ℝ) {a c : ℝ} (ha : a ≤ t) (hc : t ≤ c) :
    boundary ν L R t ≤
      weight ν t a * exp (-ν * (a - L)) + weight ν t c * exp (-ν * (R - c)) := by
  unfold boundary weight
  rw [abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonpos (sub_nonpos.mpr hc),
    ← exp_add, ← exp_add, ← mul_add, ← mul_add, sub_add_sub_cancel,
    neg_sub, add_comm (c - t), sub_add_sub_cancel]
  rcases le_total (t - L) (R - t) with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (exp_pos _).le

/-- The dependence on the length of the outer interval is completely
removed. The two geometric terms start at the two inner endpoints. -/
theorem squares_sigma_le (hν : 0 < ν) (β : ℝ) (hL : L ≤ p) (hR : (r : ℝ) ≤ R) :
    squares (sigma β ν L R) p r ≤ 2 * (squares (error β) p r +
      mass ν * exp (-ν * (p - L)) + mass ν * exp (-ν * (R - r))) := by
  let J := Finset.Ico p r
  calc
    _ ≤ ∑ j ∈ J, 2 * (error β j ^ 2 + weight ν j p * exp (-ν * (p - L)) +
        weight ν j r * exp (-ν * (R - r))) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hp, hr⟩ := Finset.mem_Ico.mp hj
      have ha : (p : ℝ) ≤ j := Nat.cast_le.mpr hp
      have hc : (j : ℝ) ≤ r := Nat.cast_le.mpr hr.le
      have hb := sq_le (exp_pos _).le (boundary_le_one hν.le (hL.trans ha) (hc.trans hR))
      unfold sigma
      exact add_sq_le.trans (mul_le_mul_of_nonneg_left (by
        rw [add_assoc]
        exact add_le_add_right (hb.trans (boundary_le ν L R j ha hc)) _) two_pos.le)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (sum_weight hν J p) (exp_pos _).le))
        (mul_le_mul_of_nonneg_right (sum_weight hν J r) (exp_pos _).le)) two_pos.le

theorem squares_sigma_bounded (hβ : 0 < β) (hν : 0 < ν)
    (hL : L ≤ p) (hR : (r : ℝ) ≤ R) :
    squares (sigma β ν L R) p r ≤
      2 * ((∑' n : ℕ, error β n ^ 2) + mass ν + mass ν) := by
  refine (squares_sigma_le hν β hL hR).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      ((summable_error_sq hβ).sum_le_tsum _ (fun _ _ => sq_nonneg _)) ?_) ?_) two_pos.le)
  · exact mul_le_of_le_one_right (mass_pos hν).le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν.le) (sub_nonneg.mpr hL)))
  · exact mul_le_of_le_one_right (mass_pos hν).le (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν.le) (sub_nonneg.mpr hR)))

variable {p r : ℕ → ℕ} {L R : ℕ → ℝ}

private theorem tendsto_boundary (hν : 0 < ν) {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun i => mass ν * exp (-ν * d i)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_mul, mul_zero] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hd.const_mul_atTop hν)).const_mul (mass ν)

theorem tendsto_squares_sigma (hβ : 0 < β) (hν : 0 < ν)
    (hp : Tendsto p atTop atTop) (hpr : ∀ᶠ i in atTop, p i ≤ r i)
    (hL : Tendsto (fun i => (p i : ℝ) - L i) atTop atTop)
    (hR : Tendsto (fun i => R i - (r i : ℝ)) atTop atTop) :
    Tendsto (fun i => squares (sigma β ν (L i) (R i)) (p i) (r i)) atTop (𝓝 0) := by
  have ht := (summable_error_sq hβ).hasSum.tendsto_sum_nat
  have he : Tendsto (fun i => squares (error β) (p i) (r i)) atTop (𝓝 0) := by
    have hd := (ht.comp (tendsto_atTop_mono' _ hpr hp)).sub (ht.comp hp)
    rw [sub_self] at hd
    refine hd.congr' ?_
    filter_upwards [hpr] with i hi
    exact (Finset.sum_Ico_eq_sub _ hi).symm
  have hs := ((he.add (tendsto_boundary hν hL)).add (tendsto_boundary hν hR)).const_mul 2
  rw [add_zero, add_zero, mul_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun i => squares_nonneg _ _ _) ?_
  filter_upwards [hL.eventually_ge_atTop 0, hR.eventually_ge_atTop 0] with i hi hj
  exact squares_sigma_le hν β (sub_nonneg.mp hi) (sub_nonneg.mp hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak
