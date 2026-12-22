module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle.Sweep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The quadratic count in `non-gaussianity/sectorstep/angle.md`,
from the normal inequalities (2). It applies to a fixed list of centers
after endpoint exchange. Only one-point marginal bounds enter the sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

variable {ι : Type*} {T : Finset ι} {z : ι → Space} {time : ι → ℕ}
  {o : Space} {A B D L r ρ c K d δ : ℝ}

private theorem area_mul_le (time : ι → ℕ) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hL : 0 < L)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hsmall : 4 * L * B ≤ 1/2) (hD : 0 ≤ D)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * ρ ≤ dist (z i) (z j))
    (hball : ∀ i ∈ T, dist (z i) o ≤ D) :
    (∑ i ∈ T, area.real (allowed T z time A B r i)) * (L * ρ ^ 3) ≤
      (D + (L+r)) ^ 3 * unitVolume * (13824 * (1 + A) * r) := by
  have hr := hρ.trans_le hρr
  rcases lt_or_ge r L with hrL | hrL
  · have h₂ : 2 * (L+r) * B ≤ 1/2 :=
      (mul_le_mul_of_nonneg_right (by linarith only [hrL] : 2 * (L+r) ≤ 4 * L) hB).trans hsmall
    have hs := sweep time hρ hρr hrL hA hB h₂ hD hsep hball
    apply le_of_mul_le_mul_right _ (mul_pos hL hr)
    linarith only [hs]
  · have hc := (packing_ball hρ hD hsep hball).trans (pow_le_pow_left₀ (by positivity)
      (show D + ρ ≤ D + (L+r) by linarith) 3)
    have hu := unitVolume_pos
    have ht : (∑ i ∈ T, area.real (allowed T z time A B r i)) ≤
        T.card * (3 * unitVolume) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, area_univ] using
        (Finset.sum_le_sum (s := T) fun i _ =>
          measureReal_mono (μ := area) (subset_univ (allowed T z time A B r i)))
    calc
      _ ≤ (T.card : ℝ) * (3 * unitVolume) * (L * ρ ^ 3) :=
        mul_le_mul_of_nonneg_right ht (by positivity)
      _ = (T.card : ℝ) * ρ ^ 3 * unitVolume * (3 * L) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hc hu.le)
        (by linarith only [hrL, hr, mul_nonneg hA hr.le]) (by positivity) (by positivity)

/-- The geometric constant depends only on the relative diameter D, the
separation c and an upper bound K for B times the diameter scale d. -/
def countConstant (D c K : ℝ) : ℝ :=
  13824 * (D+2) ^ 3 * unitVolume * (8 * (K+1)) / (min (c/2) 1) ^ 3

theorem countConstant_pos (hD : 0 ≤ D) (hc : 0 < c) (hK : 0 ≤ K) :
    0 < countConstant D c K := by
  have hv := unitVolume_pos
  unfold countConstant
  positivity

/-- Total area of the admissible normal directions. The large-r case
uses the crude packing bound, with the same final constant. -/
theorem area_sum_le (time : ι → ℕ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hc : 0 < c) (hK : B*d ≤ K) (hr : 0 < r) (hrd : r ≤ d)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → c*r ≤ dist (z i) (z j))
    (hball : ∀ i ∈ T, dist (z i) o ≤ D*d) :
    (∑ i ∈ T, area.real (allowed T z time A B r i)) ≤
      countConstant D c K * (1+A) * (d/r)^2 := by
  have hd := hr.trans_le hrd
  have hk := (mul_nonneg hB hd.le).trans hK
  let L := d / (8 * (K+1))
  let m := min (c/2) 1
  have hL : 0 < L := by unfold L; positivity
  have hm : 0 < m := by unfold m; positivity
  have hLd : L ≤ d := by
    unfold L
    exact div_le_self hd.le (by linarith only [hk])
  have hs : 4 * L * B ≤ 1/2 := by
    unfold L
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hK]
  have hsep' (i : ι) (hi : i ∈ T) (j : ι) (hj : j ∈ T) (hne : i ≠ j) :
      2 * (m*r) ≤ dist (z i) (z j) := by
    apply le_trans _ (hsep i hi j hj hne)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [show m ≤ c/2 from min_le_left _ _]) hr.le
  have hρ : m*r ≤ r := mul_le_of_le_one_left hr.le (min_le_right _ _)
  have h := area_mul_le time (mul_pos hm hr) hρ hL hA hB hs (mul_nonneg hD hd.le) hsep' hball
  apply le_of_mul_le_mul_right _ (show 0 < L * (m*r)^3 by positivity)
  refine h.trans ?_
  have hv := unitVolume_pos
  calc
    _ ≤ ((D+2)*d)^3 * unitVolume * (13824 * (1+A) * r) := by
      have hb : D*d + (L+r) ≤ (D+2)*d := by linarith only [hLd,hrd]
      gcongr
    _ = _ := by
      change _ = (13824 * (D+2)^3 * unitVolume * (8*(K+1)) / m^3) *
        (1+A) * (d/r)^2 * (L * (m*r)^3)
      unfold L
      field_simp

/-- Sum the probabilities of passing on the *same* completed new bridge.
The assumption on `n i` is marginal at each fixed center. No conditional
density after filtering or independence between centers is required. -/
theorem count {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ι → Set Ω} {n : ι → Ω → Direction}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hc : 0 < c) (hK : B*d ≤ K)
    (hr : 0 < r) (hrd : r ≤ d)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → c*r ≤ dist (z i) (z j))
    (hball : ∀ i ∈ T, dist (z i) o ≤ D*d) (hδ : 0 ≤ δ)
    (hdens : ∀ i ∈ T, ∀ S : Set Direction, MeasurableSet S →
      μ (n i ⁻¹' S) ≤ ENNReal.ofReal δ * area S)
    (he : ∀ i ∈ T, ∀ ω ∈ E i, ∀ j ∈ T, time j ≤ time i →
      ⟪(n i ω : Space), z j - z i⟫_ℝ ≤ A*r+B*‖z j-z i‖^2) :
    ∑ i ∈ T, μ (E i) ≤ ENNReal.ofReal (countConstant D c K * δ * (1+A) * (d/r)^2) := by
  let S := allowed T z time A B r
  have hp (i : ι) (hi : i ∈ T) : μ (E i) ≤ ENNReal.ofReal δ * area (S i) :=
    (measure_mono (show E i ⊆ n i ⁻¹' S i from fun ω hω => he i hi ω hω)).trans
      (hdens i hi _ (measurableSet_allowed _ _ _ _ _ _ _))
  refine (Finset.sum_le_sum hp).trans ?_
  rw [← Finset.mul_sum]
  have hsum : (∑ i ∈ T, area (S i)) = ENNReal.ofReal (∑ i ∈ T, area.real (S i)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
    exact Finset.sum_congr rfl fun _ _ => (ofReal_measureReal (measure_ne_top _ _)).symm
  rw [hsum, ← ENNReal.ofReal_mul hδ]
  refine ENNReal.ofReal_le_ofReal ?_
  exact (mul_le_mul_of_nonneg_left (area_sum_le time hA hB hD hc hK hr hrd hsep hball)
    hδ).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle
end
