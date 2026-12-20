module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Difference
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Frequency

/-! The operator-norm estimate in continuity/quenched.md, line 65.
The transposed average translates by negative offsets. Its Fourier
multiplier is therefore the mean character on the original block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open StatMech.FrontierA
open scoped Pointwise ComplexConjugate

variable {k : ℕ} {A B : Finset (DyadicTorus k)} {D : ℝ}

def blockMultiplier (A : Finset (DyadicTorus k)) (χ : Periodic.Frequency k) : ℂ :=
  (A.card : ℂ)⁻¹ * ∑ x ∈ A, χ x

theorem fourier_blockDifference (A B : Finset (DyadicTorus k)) (v : DyadicTorus k → ℝ)
    (χ : Periodic.Frequency k) :
    finiteTorusFourierCoeff (blockDifference A B v) χ =
      (blockMultiplier A χ - blockMultiplier B χ) * finiteTorusFourierCoeff v χ := by
  have h (S : Finset (DyadicTorus k)) :
      finiteTorusFourierCoeff (Periodic.blockAverage (-S) v) χ =
        blockMultiplier S χ * finiteTorusFourierCoeff v χ := by
    simp only [Periodic.fourier_blockAverage, Finset.card_neg, Finset.sum_neg_index,
      AddChar.map_neg_eq_conj, map_sum, starRingEnd_apply, star_star, blockMultiplier]
    ac_rfl
  rw [sub_mul, ← h A, ← h B]
  simp only [finiteTorusFourierCoeff, blockDifference_apply, Complex.ofReal_sub, sub_mul,
    Finset.sum_sub_distrib]

theorem norm_blockMultiplier_sub_one_le (hA : A.Nonempty) (χ : Periodic.Frequency k)
    (h : ∀ x ∈ A, ‖χ x - 1‖ ≤ D) : ‖blockMultiplier A χ - 1‖ ≤ D := by
  have hc : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hp : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have he : blockMultiplier A χ - 1 = (A.card : ℂ)⁻¹ * ∑ x ∈ A, (χ x - 1) := by
    rw [blockMultiplier, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      mul_sub, inv_mul_cancel₀ hc]
  rw [he, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul, div_le_iff₀ hp]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem normSq_blockMultiplier_sub_le (hA : A.Nonempty) (hB : B.Nonempty)
    (χ : Periodic.Frequency k)
    (hA' : ∀ x ∈ A, ‖χ x - 1‖ ≤ D * Real.sqrt (isingTorusCharacterDispersion χ))
    (hB' : ∀ x ∈ B, ‖χ x - 1‖ ≤ D * Real.sqrt (isingTorusCharacterDispersion χ)) :
    Complex.normSq (blockMultiplier A χ - blockMultiplier B χ) ≤
      (2 * D) ^ 2 * isingTorusCharacterDispersion χ := by
  have h : ‖blockMultiplier A χ - blockMultiplier B χ‖ ≤
      2 * D * Real.sqrt (isingTorusCharacterDispersion χ) := by
    rw [← sub_sub_sub_cancel_right _ _ (1 : ℂ), mul_assoc, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (norm_blockMultiplier_sub_one_le hA χ hA')
      (norm_blockMultiplier_sub_one_le hB χ hB'))
  have hd : 0 ≤ isingTorusCharacterDispersion χ :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [Complex.normSq_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hd])

theorem frequencyCost_blockDifference_le (hA : A.Nonempty) (hB : B.Nonempty)
    (hA' : ∀ χ : Periodic.Frequency k, ∀ x ∈ A,
      ‖χ x - 1‖ ≤ D * Real.sqrt (isingTorusCharacterDispersion χ))
    (hB' : ∀ χ : Periodic.Frequency k, ∀ x ∈ B,
      ‖χ x - 1‖ ≤ D * Real.sqrt (isingTorusCharacterDispersion χ))
    (v : DyadicTorus k → ℝ) :
    Infrared.frequencyCost (blockDifference A B v) ≤ (2 * D) ^ 2 * ∑ i, (v i) ^ 2 := by
  have hc : 0 < (Fintype.card (DyadicTorus k) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [Infrared.frequencyCost, div_le_iff₀ hc, mul_assoc, mul_comm _ (Fintype.card _ : ℝ),
    ← Periodic.parseval, Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 Finset.univ)
    (fun χ _ _ => mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)))
  refine Finset.sum_le_sum fun χ hχ => ?_
  have hd := isingTorusCharacterDispersion_pos_of_ne_zero χ (Finset.mem_erase.mp hχ).1
  rw [fourier_blockDifference, Complex.normSq_mul, div_le_iff₀ hd, mul_right_comm _ _ _]
  exact mul_le_mul_of_nonneg_right (normSq_blockMultiplier_sub_le hA hB χ (hA' χ) (hB' χ))
    (Complex.normSq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
