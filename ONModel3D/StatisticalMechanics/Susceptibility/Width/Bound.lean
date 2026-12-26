module

public import ONModel3D.StatisticalMechanics.Susceptibility.Width.Weight
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Recursion
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Green

/-! Absorb the fourth moment outside radius 4q by shell contraction. The
second and fourth moments then bound the square-root sum at width q. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Width

open Finset Filter
open PhaseDiagram.Decay.Radial (rad tendsto_box)

variable {β : ℝ} {T : Site → ℝ} {q : ℕ}

theorem fourth (H : Kernel.CutBound β T) (hq : 0 < q)
    (hc : 384 * β * Moment.radial T ≤ (q : ℝ) ^ 3) :
    (∑' x, (rad x : ℝ) ^ 4 * T x) ≤ 32 * (q : ℝ) ^ 2 * Moment.radial T := by
  unfold Moment.radial at hc ⊢
  refine (H.inner 4 hq (by linarith only [hc])).trans ?_
  have hs : (∑' x, if rad x < 4*q then (rad x : ℝ) ^ 4 * T x else 0) ≤
      (4 * (q : ℝ)) ^ 2 * ∑' x, (rad x : ℝ) ^ 2 * T x := by
    rw [← tsum_mul_left]
    have hn (x : Site) : 0 ≤ (rad x : ℝ) ^ 4 * T x :=
      mul_nonneg (by positivity) (H.nonneg x)
    have ht := H.moment 4
    refine (Summable.of_nonneg_of_le (fun x => ite_nonneg (hn x) le_rfl)
      (fun x => by split_ifs; exact le_rfl; exact hn x) ht).tsum_le_tsum
        (fun x => ?_) ((H.moment 2).mul_left _)
    split_ifs with hx
    · have hr : (rad x : ℝ) ≤ 4 * q := by exact_mod_cast hx.le
      rw [← mul_assoc, show (rad x : ℝ) ^ 4 = ((rad x : ℝ) ^ 2) * (rad x : ℝ) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr _) (sq_nonneg _))
        (H.nonneg x)
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (H.nonneg x))
  exact (mul_le_mul_of_nonneg_left hs zero_le_two).trans_eq (by ring)

theorem box_bound (H : Kernel.CutBound β T) (ht : ∀ x, T x ≤ 1) (hq : 0 < q)
    (hc : 384 * β * Moment.radial T ≤ (q : ℝ) ^ 3) (hm : Moment.radial T ≤ (q : ℝ) ^ 3)
    (R : ℕ) : (∑ x ∈ box R, Real.sqrt (T x)) ≤ 118 * (q : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h2 : (∑ x ∈ box R, (rad x : ℝ) ^ 2 * T x) / q ≤ (q : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity), ← pow_succ]
    exact ((H.moment 2).sum_le_tsum _ fun x _ => mul_nonneg (sq_nonneg _) (H.nonneg x)).trans hm
  have h4 : (∑ x ∈ box R, (rad x : ℝ) ^ 4 * T x) / (q : ℝ) ^ 3 ≤ 32 * (q : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    refine ((H.moment 4).sum_le_tsum _ fun x _ =>
      mul_nonneg (by positivity) (H.nonneg x)).trans ?_
    exact (fourth H hq hc).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  refine (sum_le_sum fun x _ => point h1 (rad x) (H.nonneg x) (ht x)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← sum_div, ← sum_div]
  linarith only [envelope_sum (show (0 : ℝ) < q by positivity) R, h2, h4]

theorem bound (H : Kernel.CutBound β T) (ht : ∀ x, T x ≤ 1) (hq : 0 < q)
    (hc : 384 * β * Moment.radial T ≤ (q : ℝ) ^ 3) (hm : Moment.radial T ≤ (q : ℝ) ^ 3) :
    (∑' x, Real.sqrt (T x)) ≤ 118 * (q : ℝ) ^ 2 := by
  refine Real.tsum_le_of_sum_le (fun x => Real.sqrt_nonneg _) fun S => ?_
  obtain ⟨R,hR⟩ := (tendsto_box.eventually (eventually_ge_atTop S)).exists
  exact (sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => Real.sqrt_nonneg _)).trans
    (box_bound H ht hq hc hm R)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Width
