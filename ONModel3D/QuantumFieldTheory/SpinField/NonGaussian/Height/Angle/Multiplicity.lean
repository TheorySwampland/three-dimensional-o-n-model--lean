module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle.Packing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The spherical sweep of `non-gaussianity/sectorstep/angle.md`.
For the last arrival whose sector contains y, all earlier centers
covering y satisfy a single quadratic normal inequality. Ties use
the same inequality, so no ordering of simultaneous arrivals is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

variable {ι : Type*} {T : Finset ι} {z : ι → Space} {time : ι → ℕ}
  {y : Space} {A B L r ρ : ℝ}

/-- The directions allowed by (2), with B incorporating the inverse
length of the new wave. This set is fixed before averaging that wave. -/
def allowed (T : Finset ι) (z : ι → Space) (time : ι → ℕ) (A B r : ℝ) (i : ι) :
    Set Direction :=
  {u | ∀ j ∈ T, time j ≤ time i →
    ⟪(u : Space), z j - z i⟫_ℝ ≤ A * r + B * ‖z j - z i‖ ^ 2}

theorem measurableSet_allowed (T : Finset ι) (z : ι → Space) (time : ι → ℕ)
    (A B r : ℝ) (i : ι) : MeasurableSet (allowed T z time A B r i) := by
  have hc (j : ι) : Continuous (fun u : Direction => ⟪(u : Space), z j - z i⟫_ℝ) :=
    (continuous_subtypeVal : Continuous (Subtype.val : Direction → Space)).inner continuous_const
  simp only [allowed, ofPred_forall]
  exact (isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (hc j) continuous_const).measurableSet

private theorem normal_square {x w : Space} {u : Direction} {t : ℝ}
    (ht : 0 < t) (he : y - x = t • (u : Space)) :
    dist y w ^ 2 = t ^ 2 - 2 * t * ⟪(u : Space), w - x⟫_ℝ + ‖w - x‖ ^ 2 := by
  rw [dist_eq_norm_sub, ← sub_sub_sub_cancel_right y w x, he, norm_sub_sq_real,
    norm_smul, norm_direction, mul_one, Real.norm_of_nonneg ht.le, real_inner_smul_left,
    mul_assoc]

/-- Euclidean distance of any earlier covering center from a last one. -/
theorem cluster {i j : ι} (hr : 0 < r) (hrL : r < L) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hsmall : 2 * (L+r) * B ≤ 1/2)
    (hi : y ∈ sector (z i) L (L+r) (allowed T z time A B r i))
    (hj : j ∈ T) (hji : time j ≤ time i) (hy : dist y (z j) < L+r) :
    dist (z j) (z i) ^ 2 ≤ 16 * L * (1 + A) * r := by
  obtain ⟨u, hu, t, ht, he⟩ := hi
  have hL := hr.trans hrL
  have ht₀ := hL.trans_le ht.1
  have hv := mul_le_mul_of_nonneg_left (hu j hj hji) ht₀.le
  have htB : 2 * t * B ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2.le zero_le_two) hB).trans
      hsmall
  have hq := mul_le_mul_of_nonneg_right htB (sq_nonneg ‖z j - z i‖)
  have ha := mul_le_mul_of_nonneg_right
    (show t ≤ 2*L by linarith only [ht.2, hrL]) (mul_nonneg hA hr.le)
  have hlow := pow_le_pow_left₀ hL.le ht.1 2
  have hup := pow_le_pow_left₀ dist_nonneg hy.le 2
  rw [normal_square (w := z j) ht₀ he] at hup
  rw [dist_eq_norm_sub]
  linarith only [hup, hlow, hq, hv, ha, mul_le_mul_of_nonneg_right hrL.le hr.le,
    show 0 ≤ L*r by positivity, show 0 ≤ L*A*r by positivity]

/-- Every subfamily covering the same point has cardinality at most
`13824 * (1+A) * L / r` times the inverse cubed separation factor. -/
theorem multiplicity {Y : Finset ι} (hρ : 0 < ρ) (hρr : ρ ≤ r) (hrL : r < L)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hsmall : 2 * (L+r) * B ≤ 1/2)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 * ρ ≤ dist (z i) (z j))
    (hsub : Y ⊆ T) (hy : ∀ i ∈ Y, y ∈ sector (z i) L (L+r) (allowed T z time A B r i)) :
    (Y.card : ℝ) * ρ ^ 3 ≤ 13824 * L * (1 + A) * r ^ 2 := by
  have hr := hρ.trans_le hρr
  have hL := hr.trans hrL
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨i, hi, hlast⟩ := Y.exists_max_image time hne
  let R := Real.sqrt (16 * L * (1 + A) * r)
  have hs : R ^ 2 = 16 * L * (1 + A) * r := Real.sq_sqrt (by positivity)
  have hrR : 3 * r ≤ R := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [hs]
    linarith only [mul_le_mul_of_nonneg_right hrL.le hr.le,
      show 0 ≤ L*r by positivity, show 0 ≤ L*A*r by positivity]
  have hrad (j : ι) (hj : j ∈ Y) : dist (z j) y ∈ Ico L (L+r) := by
    rw [dist_comm]
    exact mem_sector hL (hy j hj)
  have hnear (j : ι) (hj : j ∈ Y) : dist (z j) (z i) ≤ R := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [hs]
    exact cluster hr hrL hA hB hsmall (hy i hi) (hsub hj) (hlast j hj)
      (mem_sector hL (hy j hj)).2
  have h := packing_shell hρ hρr hrL hrR
    (fun j hj k hk => hsep j (hsub hj) k (hsub hk)) hrad hnear
  rw [hs] at h
  exact h.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Angle
end
