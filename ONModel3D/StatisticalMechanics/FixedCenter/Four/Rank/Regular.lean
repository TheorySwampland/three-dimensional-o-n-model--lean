module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Level

/-! Each eigenvalue shell costs at most a constant times its
radius, the common error majorant and the square of the slack. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Filter PhaseDiagram Moderate
open Finset
open scoped Topology

variable {T : Type} [Fintype T] [DecidableEq T] {K : Matrix T T ℝ}
  {p L Y M : ℝ} {n i j : ℕ} {B : ℕ → Matrix T T ℝ} {f : ℕ → ℝ}

namespace Estimates

theorem total (h : Estimates K p L Y n B f) : K.trace ≤ Y := by
  refine le_trans (b := ∑ _i : T, (1:ℝ)) (sum_le_sum fun i _ => h.diag i) ?_
  simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one] using h.card

theorem shell_le (h : Estimates K p L Y n B f) (hi : i ≤ n) (hj : j < i) :
    price L (j+1) * size K (B j) (f j) ≤ 8 * L^2 * radius i * Y := by
  have hr := radius_pos j
  have he := h.size_le (hj.le.trans hi)
  refine (mul_le_mul_of_nonneg_left he (price_pos h.positive _).le).trans ?_
  calc
    _ = 8 * L^2 * radius j * Y := by rw [price, radius_succ]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (radius_mono hj.le) (by positivity)) h.nonneg

theorem regular (h : Estimates K p L Y n B f) (hi : i ≤ n) :
    mass (lower h.psd (4 * price L i)) ≤ L^4 * radius i * Y := by
  have hl := h.positive
  have hy := h.nonneg
  have hr := radius_pos i
  have hb : 4 * price L 0 * K.trace ≤ 4 * L^3 * radius i * Y := by
    have he : price L 0 = L := by simp [price, radius]
    rw [he]
    have h1 : L ≤ L^3 := le_self_pow₀ h.one (by decide)
    refine (mul_le_mul_of_nonneg_left h.total (by positivity : (0:ℝ) ≤ 4*L)).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 4)).trans
        (le_mul_of_one_le_right (by positivity) (radius_one i))) hy
  have hs : ∑ j ∈ range i, price L (j+1) * size K (B j) (f j) ≤ 8 * L^3 * radius i * Y := by
    refine (sum_le_sum fun j hj => h.shell_le hi (mem_range.mp hj)).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (h.length hi) (by positivity :
      (0:ℝ) ≤ 8 * L^2 * radius i * Y)).trans_eq (by ring)
  refine (lower_le h.psd (fun j hj => h.scale j (hj.trans hi))).trans ?_
  rw [shells]
  refine le_trans (b := 132 * L^3 * radius i * Y) (by linarith only [hb, hs]) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (absorb h.slack (by norm_num) (by decide)) hr.le) hy

theorem pair_loss (h : Estimates K p L Y n B f) (hi : i ≤ n) :
    loss h.psd (4 * price L i) (price L i) ≤ L^5 * radius i * Y := by
  have hl := h.positive
  have hy := h.nonneg
  have hr := radius_pos i
  have hh := mul_le_mul_of_nonneg_left (h.trace_le hi)
    (mul_nonneg zero_le_two (price_pos hl i).le)
  have he : 2 * price L i * (8 * L / radius i * Y) = 16 * L^2 * radius i * Y := by
    rw [price]
    field_simp
    ring
  rw [he] at hh
  have hm : 16 * L^2 * radius i * Y ≤ 16 * L^4 * radius i * Y := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.one (by decide : 2 ≤ 4))
        (by norm_num)) hr.le) hy
  rw [loss]
  refine le_trans (b := 20 * L^4 * radius i * Y) (by linarith only [h.regular hi, hh, hm]) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (absorb h.slack (by norm_num) (by decide)) hr.le) hy

theorem rank (h : Estimates K p L Y n B f) (hj : j ≤ n) :
    ((indices h.psd (4 * price L n)).card : ℝ) ≤ 8 * p / radius j * Y := by
  have hl := h.positive
  have hp := h.pos
  have hy := h.nonneg
  have hr := radius_pos j
  have hr' := radius_pos n
  have ha : 1 ≤ 4 * p * radius n^2 := by
    have he := pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀ (by positivity : 0 < √p)).mp h.large) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hp.le] at he
    linarith only [he]
  refine ((h.scale n le_rfl).rank_le h.psd (price_pos hl _)).trans ?_
  rw [div_le_iff₀ (price_pos hl n)]
  refine (h.size_le le_rfl).trans ?_
  calc
    _ ≤ (2 * L / radius j * Y) * (4 * p * radius n^2) := by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) ha)
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hr
        (radius_mono hj)) hy
    _ = _ := by rw [price]; ring

end Estimates

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
