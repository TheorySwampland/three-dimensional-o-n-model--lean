module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Spacing

/-! Error budgets for the first admissible classes. Width times
radius is constant, so each level pays the same amount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Filter PhaseDiagram Moderate
open Finset
open scoped Topology

variable {T : Type} [Fintype T] [DecidableEq T] {K : Matrix T T ℝ}
  {p L Y M : ℝ} {n i j : ℕ} {B : ℕ → Matrix T T ℝ} {f : ℕ → ℝ}

variable {b m : ℕ}

theorem Spacing.price_le (h : Spacing L M n b m) :
    4 * price L (b+m) ≤ L^20 / M^4 := by
  have hl := h.positive
  have hm := h.field
  rw [price]
  calc
    _ ≤ 4 * (L * (4 * L^5 / M^2)^2) := by
      have := radius_pos (b+m)
      gcongr
      exact h.length
    _ = 64 * L^11 / M^4 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (absorb h.slack (by norm_num) (by decide)) (by positivity)

namespace Estimates

theorem bin_cost (h : Estimates K p L Y n B f) (hs : Spacing L M n b m) (j : ℕ) :
    4 * width (radius b) (b+m) j *
      (lowTail K (B (b+m-j)) (width (radius b) (b+m) j) + 2 * f (b+m-j)) ≤
        16 * L * p * Y := by
  have hv := width_nonneg (radius_pos b).le (b+m) j
  have ha : lowTail K (B (b+m-j)) (width (radius b) (b+m) j) ≤
      lowTail K (B (b+m-j)) (L / radius (b+m-j)) := by
    refine sum_le_sum fun i _ => max_le_max (sub_le_sub_left ?_ _) le_rfl
    exact div_le_div_of_nonneg_right hs.lower (radius_pos _).le
  have hb := h.charge _ ((Nat.sub_le (b+m) j).trans hs.fits)
  have hc : lowTail K (B (b+m-j)) (width (radius b) (b+m) j) + 2 * f (b+m-j) ≤
      2 * (p * radius (b+m-j) * Y) := by
    linarith only [ha, hb, lowTail_nonneg K (B (b+m-j)) (L / radius (b+m-j))]
  refine (mul_le_mul_of_nonneg_left hc (by positivity :
    0 ≤ 4 * width (radius b) (b+m) j)).trans ?_
  have he := width_mul (radius b) (b+m) j
  have hd := mul_le_mul_of_nonneg_right (he.le.trans hs.upper.le) (mul_nonneg h.pos.le h.nonneg)
  linarith only [hd]

theorem cost (h : Estimates K p L Y n B f) (hs : Spacing L M n b m) :
    ∑ j ∈ range m, 4 * width (radius b) (b+m) j *
      (lowTail K (B (b+m-j)) (width (radius b) (b+m) j) + 2 * f (b+m-j)) ≤
        L^20 * p * Y := by
  have hl := h.positive
  have hp := h.pos
  have hy := h.nonneg
  refine (sum_le_sum fun j _ => h.bin_cost hs j).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have hm := h.length (show m ≤ n from (Nat.le_add_left m b).trans hs.fits)
  calc
    _ ≤ L * (16 * L * p * Y) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = 16 * L^2 * p * Y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (absorb h.slack (by norm_num) (by decide)) hp.le) hy

theorem count (h : Estimates K p L Y n B f) (hs : Spacing L M n b m) : (m : ℝ) + 1 ≤ L :=
  (add_le_add_left (Nat.cast_le.mpr ((Nat.le_add_left m b).trans hs.fits)) _).trans h.levels

theorem error_bound (h : Estimates K p L Y n B f) (hs : Spacing L M n b m) :
    18 * (m + 1 : ℝ)^2 * loss h.psd (4 * price L (b+m)) (price L (b+m)) ≤
      L^20 / M^2 * Y := by
  have hl := h.positive
  have hy := h.nonneg
  have hm := hs.field
  have hr := radius_pos (b+m)
  have hp := price_pos hl (b+m)
  calc
    _ ≤ 18 * L^2 * (L^5 * radius (b+m) * Y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (h.count hs) 2) (by norm_num)) (h.pair_loss hs.fits)
        (loss_nonneg _ _ hp.le) (by positivity)
    _ ≤ 18 * L^2 * (L^5 * (4 * L^5 / M^2) * Y) := by gcongr; exact hs.length
    _ = 72 * L^12 / M^2 * Y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (absorb h.slack (by norm_num) (by decide)) (sq_nonneg _)) hy

theorem groups (h : Estimates K p L Y n B f) (hgood : Suitable p L M) :
    Upper.Groups K M L (L^20 * p * Y) (L^20 / M^2 * Y) := by
  obtain ⟨b, m, hs⟩ := hgood.spacing h.large
  let v := width (radius b) (b+m)
  have hv : ∀ j ≤ m, 0 ≤ v j := fun j _ => width_nonneg (radius_pos _).le _ j
  have hv' : 1 ≤ 4 * v m := by norm_num [v, Spacing.stop]
  have hv'' : ∀ j < m, v (j+1) ≤ 2 * v j := fun j hj =>
    (width_succ _ (hj.trans_le (Nat.le_add_left m b))).le
  have hs' (j : ℕ) (_ : j < m) := h.scale _ ((Nat.sub_le (b+m) j).trans hs.fits)
  have hm (j : ℕ) (_ : j < m) : price L (b+m-j) ≤ price L (b+m) :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (radius_pos _).le (radius_mono (Nat.sub_le _ _)) _) h.positive.le
  obtain ⟨bin, hb, he, hc, hf⟩ := pointwise h.psd h.diag (4 * price L (b+m))
    (price_pos h.positive (b+m)).le hv hv' hv'' (B := fun j => B (b+m-j))
    (F := fun j => price L (b+m-j)) (f := fun j => f (b+m-j)) hs' hm
  refine ⟨m, v, bin, h.count hs, hb, hv, fun j _ => hs.lower_le j,
    fun _ hj => Spacing.upper_le hj b, hs.start_le, ?_, he.trans (h.cost hs),
    hf.trans (h.error_bound hs)⟩
  intro j hj c hc' hc''
  exact (hc j hj c hc' hc'').trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hs.price_le (energy_nonneg c)))

end Estimates

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
