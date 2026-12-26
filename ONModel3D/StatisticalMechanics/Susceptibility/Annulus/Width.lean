module

public import ONModel3D.StatisticalMechanics.Susceptibility.Annulus.Definition

/-! Enlarge the moment scale by a fixed factor to spend at most one
quarter of the mass. The squared scale in the remaining bound then
gives the logarithm of response/annulus.md (1). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Annulus

open Filter
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (fieldKernel)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {p : ℕ} {s : ℝ}

theorem width_pos (hs : 1 < s) : 0 < width s := by
  have hl := Real.log_pos hs
  have hp := zero_lt_one.trans hs
  unfold width
  positivity

theorem Input.quarter (h : Input β i j p) (hp : 1 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ s : ℝ in atTop, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (∑' x, fieldKernel β i j t x) = s →
      (∑' x : Site, (rad x : ℝ) ^ p * fieldKernel β i j t x) / (K * width s) ^ p ≤ s / 4 := by
  obtain ⟨C, hC, hm⟩ := h
  let K := 1 + 4 * C
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hK' := zero_lt_one.trans_le hK
  have hk : 4 * C ≤ K ^ p := by
    exact (le_add_of_nonneg_left zero_le_one).trans
      (by simpa using pow_le_pow_right₀ hK hp)
  refine ⟨K, hK', ?_⟩
  filter_upwards [hm, eventually_gt_atTop 1] with s he hs t ht ht' hh
  have hw := width_pos hs
  have hs' := zero_lt_one.trans hs
  rw [div_le_iff₀ (by positivity), mul_pow]
  refine (he t ht ht' hh).trans ?_
  calc
    _ = s / 4 * (4 * C * (width s) ^ p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (by positivity))
      (by positivity)

theorem log_product {R : ℕ} {K A X u : ℝ} (hs : 1 < s) (hK : 0 < K) (hA : 0 < A)
    (hx : s = 8 * X) (hr : Real.log R ≤ 2 * Real.log s)
    (hm : s ≤ 5616 * (A * u) * (K * width s) ^ 2) :
    1 / (89856 * A * K ^ 2) * Real.log R ≤ u * X := by
  have hl := Real.log_pos hs
  have hs' := zero_lt_one.trans hs
  rw [width, mul_pow, div_pow, Real.sq_sqrt hl.le, ← mul_div_assoc, ← mul_div_assoc,
    le_div_iff₀ hl] at hm
  have ha : Real.log s ≤ 5616 * (A * u) * K ^ 2 * s := by
    apply le_of_mul_le_mul_left _ hs'
    exact hm.trans_eq (by ring)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  refine hr.trans ((mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_)
  rw [hx]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Annulus
