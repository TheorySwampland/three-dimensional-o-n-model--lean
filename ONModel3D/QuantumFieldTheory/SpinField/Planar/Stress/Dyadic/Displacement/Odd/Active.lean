module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Definition

/-!
# A sixth-moment estimate on the active subset
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

/-- Values below threshold have been removed. With only one active
site there is no factor depending on the number of sites. Otherwise
one pays for a single other large site in the double sum. -/
theorem active {ι : Type} [DecidableEq ι] (S : Finset ι) (hS : S.Nonempty)
    (x y : ι → ℝ) {L : ℝ} (hL : 0 < L)
    (hy : ∀ a ∈ S, |y a| ≤ |x a|) (hs : ∀ a ∈ S, y a ≠ 0 → L ≤ |x a|) :
    |∑ a ∈ S, y a| ^ 6 ≤ (∑ a ∈ S, |x a| ^ 6) +
      ((S.card : ℝ)^6 / L^6) *
        ∑ a ∈ S, ∑ b ∈ S.erase a, |x a| ^ 6 * |x b| ^ 6 := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S (fun a => |x a|) hS
  by_cases hz : ∀ j ∈ S, j ≠ i → y j = 0
  · rw [Finset.sum_eq_single i hz (fun h => (h hi).elim)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hy _ hi) _).trans ?_
    exact (Finset.single_le_sum (f := fun a => |x a| ^ 6) (fun _ _ => by positivity) hi).trans
      (le_add_of_nonneg_right (by positivity))
  push Not at hz
  obtain ⟨j, hj, hji, hj'⟩ := hz
  have he : |∑ a ∈ S, y a| ≤ (S.card : ℝ) * |x i| := by
    rw [← nsmul_eq_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_card_nsmul _ _ _ fun a ha => (hy a ha).trans (hmax a ha))
  have hc : |x i| ^ 6 * L ^ 6 ≤ ∑ a ∈ S, ∑ b ∈ S.erase a, |x a| ^ 6 * |x b| ^ 6 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le (hs j hj hj') 6)
      (by positivity : 0 ≤ |x i| ^ 6)).trans ?_
    exact (Finset.single_le_sum (f := fun b => |x i| ^ 6 * |x b| ^ 6)
      (fun _ _ => by positivity) (Finset.mem_erase.mpr ⟨hji, hj⟩)).trans
      (Finset.single_le_sum (f := fun a => ∑ b ∈ S.erase a, |x a| ^ 6 * |x b| ^ 6)
        (fun _ _ => by positivity) hi)
  refine (pow_le_pow_left₀ (abs_nonneg _) he _).trans
    ((le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hc (by positivity :
      0 ≤ (S.card : ℝ)^6 / L^6)).trans (le_add_of_nonneg_left (by positivity))))
  rw [mul_pow]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Odd
end
