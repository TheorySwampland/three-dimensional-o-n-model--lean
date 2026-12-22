module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle.Multiplicity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integration of the overlap bound in `non-gaussianity/sectorstep/angle.md`.
The angular sets are deterministic once the arrival list and the centers
are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

variable {ι : Type*} {T : Finset ι} {z : ι → Space} {time : ι → ℕ}
  {o : Space} {A B D L r ρ : ℝ}

/-- Integrate the pointwise covering estimate on a finite union. -/
theorem sum_volume_le {S : ι → Set Space} {Ω : Set Space} {p q : ℝ}
    (hm : ∀ i ∈ T, MeasurableSet (S i)) (hs : ∀ i ∈ T, S i ⊆ Ω)
    (hΩ : MeasurableSet Ω) (hf : volume Ω ≠ ∞)
    (h : ∀ y ∈ Ω, ∀ Y ⊆ T, (∀ i ∈ Y, y ∈ S i) → (Y.card : ℝ) * p ≤ q) :
    (∑ i ∈ T, volume.real (S i)) * p ≤ volume.real Ω * q := by
  classical
  have hi (i : ι) (hj : i ∈ T) :
      Integrable ((S i).indicator (fun _ => p)) volume :=
    (integrable_indicator_iff (hm i hj)).mpr
      (integrableOn_const (measure_ne_top_of_subset (hs i hj) hf))
  have hk : Integrable (Ω.indicator (fun _ => q)) volume :=
    (integrable_indicator_iff hΩ).mpr (integrableOn_const hf)
  have hpoint : (fun y => ∑ i ∈ T, (S i).indicator (fun _ => p) y) ≤
      Ω.indicator (fun _ => q) := by
    intro y
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy]
      simp only [indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact h y hy _ (Finset.filter_subset _ _) fun _ hj => (Finset.mem_filter.mp hj).2
    · rw [indicator_of_notMem hy]
      exact (Finset.sum_eq_zero fun i hi =>
        indicator_of_notMem (mt (@hs i hi y) hy) _).le
  have hsum := integral_mono (integrable_finsetSum _ hi) hk hpoint
  rw [integral_finsetSum _ hi, integral_indicator_const q hΩ, smul_eq_mul] at hsum
  rw [Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) hsum
  intro i hj
  rw [integral_indicator_const _ (hm i hj), smul_eq_mul]

/-- Each sector costs L²r times its area and lies in one common ball.
At each point only a shell of separated centers can contribute. -/
theorem sweep (time : ι → ℕ) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hrL : r < L)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hsmall : 2 * (L+r) * B ≤ 1/2) (hD : 0 ≤ D)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * ρ ≤ dist (z i) (z j))
    (hball : ∀ i ∈ T, dist (z i) o ≤ D) :
    (∑ i ∈ T, area.real (allowed T z time A B r i)) * (L ^ 2 * r) * ρ ^ 3 ≤
      (D + (L+r)) ^ 3 * unitVolume * (13824 * L * (1 + A) * r ^ 2) := by
  have hr := hρ.trans_le hρr
  have hL := hr.trans hrL
  let S (i : ι) := sector (z i) L (L+r) (allowed T z time A B r i)
  have hm (i : ι) (_ : i ∈ T) : MeasurableSet (S i) :=
    measurableSet_sector _ hL (by positivity) (measurableSet_allowed _ _ _ _ _ _ _)
  have hs (i : ι) (hi : i ∈ T) : S i ⊆ ball o (D + (L+r)) := by
    intro y hy
    refine mem_ball.mpr ((dist_triangle y (z i) o).trans_lt ?_)
    exact (add_lt_add_of_lt_of_le (mem_sector hL hy).2 (hball i hi)).trans_eq (add_comm _ _)
  rw [Finset.sum_mul, ← volume_ball o (show 0 < D + (L+r) by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ =>
    sector_lower (z i) hL hr (measurableSet_allowed _ _ _ _ _ _ _)) (by positivity)) ?_
  exact sum_volume_le hm hs measurableSet_ball measure_ball_lt_top.ne fun _ _ _ hsub hy =>
    multiplicity hρ hρr hrL hA hB hsmall hsep hsub hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle
end
