module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output.Compare

/-! Summing the replacement error over all displacements in the box.
The near box is fixed as a fraction of the radius before the smoothing
width is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output

open Finset MeasureTheory Filter
open Threshold (BoundaryState)
open Ratio (relative Steady Smooth)
open Backward.Double (band Setting mem_band)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {n k w : ℕ} {ε : ℝ}

theorem outside (hk : k ≤ n) :
    box (2 * 2 ^ n) \ box (2 ^ (n - k)) ⊆ band (k + 1) n := by
  intro x hx
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
  have h3 := Nat.lt_of_not_ge (fun h => h2 (radius_le.mp h))
  have h4 : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) _
  refine mem_band.mpr ⟨(radius_le.mpr h1).trans (Nat.mul_le_mul_right _ h4), ?_⟩
  calc 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.le_succ k)) h3.le

theorem box_card (n : ℕ) : ((box (2 * 2 ^ n)).card : ℝ) ≤ 125 * ((2 : ℝ) ^ n) ^ 3 := by
  rw [Pressure.box_card]
  push_cast
  refine (pow_le_pow_left₀ (by positivity) (show 2 * (2 * (2 : ℝ) ^ n) + 1 ≤ 5 * 2 ^ n by
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]) 3).trans_eq ?_
  ring

theorem outside_sum (h : BoundaryState β ν) (hij : i ≠ j) (hs : Setting i j ν)
    (hf : Chain.IsFree i j ν) (he : Exhausted i j ν) (hu : Steady i j ν)
    (hm : Smooth i j ν) (k : ℕ) (hε : 0 < ε) :
    ∃ W : ℕ, ∀ w ≥ W, ∀ᶠ n in atTop,
      ∑ x ∈ box (2 * 2 ^ n) \ box (2 ^ (n - k)), max 0 (residual i j ν n w x) ≤
        ((2 : ℝ) ^ n) ^ 3 * ε := by
  obtain ⟨W, hW⟩ := residual_far h hij hs hf hu hm (k + 1) (ε := ε / 2000) (by positivity)
  refine ⟨W, fun w hw => ?_⟩
  filter_upwards [hW w hw, error_sum h hij hs.amplitude hf he hu (k + 1) (half_pos hε),
    eventually_ge_atTop k] with n hn h1 hk
  let S := box (2 * 2 ^ n) \ box (2 ^ (n - k))
  have h2 : ∑ x ∈ S, error i j ν n x ≤ ((2 : ℝ) ^ n) ^ 3 * (ε / 2) :=
    (sum_le_sum_of_subset_of_nonneg (outside hk) (fun _ _ _ => abs_nonneg _)).trans h1
  have h3 : (S.card : ℝ) ≤ 125 * ((2 : ℝ) ^ n) ^ 3 :=
    (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (box_card n)
  refine (sum_le_sum fun _ hx => hn _ (outside hk hx)).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  exact (add_le_add h2 (mul_le_mul_of_nonneg_right h3 (by positivity))).trans_eq (by ring)

theorem residual_sum (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hs : Setting i j ν) (hf : Chain.IsFree i j ν)
    (he : Exhausted i j ν) (hu : Steady i j ν) (hm : Smooth i j ν) (hε : 0 < ε) :
    ∃ W : ℕ, 0 < W ∧ ∀ w ≥ W, ∀ᶠ n in atTop,
      ∑ x ∈ box (2 * 2 ^ n), max 0 (residual i j ν n w x) ≤ ((2 : ℝ) ^ n) ^ 3 * ε := by
  obtain ⟨B, _, hB⟩ := second_sum h hij hs hu
  obtain ⟨C, _, hC⟩ := both_sum hN h hij hq
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (ε / 2) / (|B| + 2 * |C| + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 : (B + 2 * C) / 2 ^ k ≤ ε / 2 := by
    rw [one_div, inv_pow] at hk
    have h2 := (lt_div_iff₀ (by positivity)).mp hk
    rw [div_eq_inv_mul]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans h2.le
    linarith [le_abs_self B, le_abs_self C]
  obtain ⟨W, hW⟩ := outside_sum h hij hs hf he hu hm k (half_pos hε)
  refine ⟨max W (2 ^ k), lt_max_of_lt_right (Nat.two_pow_pos k), fun w hw => ?_⟩
  obtain ⟨hw1, hw2⟩ := max_le_iff.mp hw
  filter_upwards [hW w hw1, hB k, eventually_ge_atTop k] with n hn h2 hnk
  have hsub : box (2 ^ (n - k)) ⊆ box (2 * 2 ^ n) :=
    Ratio.box_mono ((Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)).trans
      (Nat.le_mul_of_pos_left _ two_pos))
  rw [← sum_sdiff hsub]
  refine (add_le_add hn ((sum_le_sum fun x _ => residual_near h hij n w x).trans ?_)).trans_eq
    (show ((2 : ℝ) ^ n) ^ 3 * (ε / 2) + (2 ^ n) ^ 3 * (ε / 2) = _ by ring)
  rw [sum_add_distrib, ← mul_sum]
  refine (add_le_add h2 (mul_le_mul_of_nonneg_left (hC k n w hnk hw2) two_pos.le)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity))
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Output
end
