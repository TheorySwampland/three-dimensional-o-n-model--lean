module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Outside
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Power
import Mathlib.Tactic

/-! A pointwise spectral error of order L to the power −a gives a
summable squared error of order L to the power −a/4. The stronger
estimate on omitted frequencies still applies when a ≤ 1/2. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter
open Excess (lower upper)
open scoped Topology

variable {N L : ℕ+} {β ρ m δ a t : ℝ} {r : ℕ} {k : Frequency}

theorem comparison_power {C b : ℝ} (ha : a ≤ 1/2) (hC : 0 ≤ C) (hb : 1 ≤ b)
    (hr : 0 < r) (ht : 0 < t) (hbt : 1 ≤ b * t) (i : Fin N) (f : Frequency → ℝ)
    (h : fundamental L r k → |f k - target r t i k| ≤ C / (L.val:ℝ)^a ∧
      |f k| ≤ C * b / height k ^ 2) :
    |restricted L r f k ^ 2 - target r t i k ^ 2| ≤
      ((C + 2 * (r:ℝ)^2)*b)^2 / (L.val:ℝ)^(a/4) * majorant k := by
  let M := (C + 2 * (r:ℝ)^2)*b
  have hb' := zero_lt_one.trans_le hb
  have hl := width_pos L
  have hpair :
      |restricted L r f k - target r t i k| ≤ M / (L.val:ℝ)^a ∧
      |restricted L r f k| + |target r t i k| ≤ M / height k ^ 2 := by
    by_cases hk : fundamental L r k
    · rw [restricted_apply hk]
      refine ⟨(h hk).1.trans (div_le_div_of_nonneg_right ?_ (by positivity)),?_⟩
      · exact (le_mul_of_one_le_right hC hb).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hb'.le)
      have hv := (target_le r ht i k).trans (propagator_le hr hb ht hbt k)
      refine (add_le_add (h hk).2 hv).trans ?_
      rw [← add_div,← add_mul]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (r:ℝ)]) hb'.le) (sq_nonneg _)
    obtain ⟨he,hu⟩ := outside_compare (k := k) (L := L) hC hb hr ht hbt i f
      (fun h' => (hk h').elim)
    refine ⟨he.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_),hu⟩
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast L.pos) ha
  refine interpolate (by positivity) (by positivity) ?_ hpair.2
  rw [← Real.rpow_mul_natCast hl.le,show a/4 * ↑(4:ℕ) = a by push_cast; ring]
  exact hpair.1

variable [NeZero r]

theorem Power.pairing_bound (h : Power N β ρ m r δ a) (hδ : 0 < δ) (ha : a ≤ 1/2) :
    ∃ K : ℝ, ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      upper δ L ^ 2 * |pairing N L β ρ m r t - d N * curvature r t| ≤
        K * (upper δ L ^ 4 / (L.val:ℝ)^(a/4)) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨(N.val:ℝ) / 2 * (C + 2 * (r:ℝ)^2)^2 * ∑' k, majorant k,?_⟩
  filter_upwards [h,(Excess.upper_far hδ).eventually_ge_atTop 1] with L hf hb t ht
  have ht' := (Excess.lower_pos δ L).trans_le ht.1
  have hbt : 1 ≤ upper δ L * t := by
    rw [Excess.lower_eq] at ht
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ (Excess.upper_pos δ L)).mp ht.1
  have hh := comparison_sum L r ht' (scaledSpectrum N L β ρ m r t)
    (fun i k => comparison_power ha hC.le hb (NeZero.pos r) ht' hbt i _ (hf t ht i k))
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg (upper δ L))).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
