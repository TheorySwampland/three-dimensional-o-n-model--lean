module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WeightedMoment
import Mathlib.Tactic.Positivity

/-! Uniform sample moments in longitudinal-zero/proof.md, line 33, and
longitudinal-zero/sparse.md, lines 62 and 83–87. Each fixed coarse level
has finitely many coordinates with a common normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open Filter MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {F : Spin N → ℝ}

theorem exists_block_moment_bound (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hF : PolynomialField.IsPolynomial F) :
    ∃ C : ℝ, 0 < C ∧ ∀ n j (b : Cell j),
      (∫ σ, blockSample ν F n j b σ ^ 2 ∂ν.toMeasure) ≤ C ∧
      (∫ σ, blockSample ν F n j b σ ^ 4 ∂ν.toMeasure) ≤ C := by
  obtain ⟨C,hC,h⟩ := exists_weighted_moments he hβ hF
  refine ⟨C * 4, by positivity, ?_⟩
  intro n j b
  have hc : ((Finset.univ : Finset (Cell (n-j))).card : ℝ) ≤ 1 * ((2 : ℝ)^n)^3 := by
    rw [Finset.card_univ, card_cell, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, one_mul]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two (Nat.sub_le n j)) 3
  obtain ⟨h₂,h₄⟩ := h (blockSite n j b) (fun _ => 1) Finset.univ ((2 : ℝ)^n) 1
    (blockSite_injective n j b) (fun _ => le_of_eq abs_one) (by simp)
    (one_le_pow₀ one_le_two) zero_le_one hc
  exact ⟨h₂.trans (mul_le_mul_of_nonneg_left (by norm_num) hC.le),
    h₄.trans (mul_le_mul_of_nonneg_left (by norm_num) hC.le)⟩

theorem exists_full_moment_bound (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hF : PolynomialField.IsPolynomial F) :
    ∃ C : ℝ, 0 < C ∧ ∀ n,
      (∫ σ, fullSample ν F n σ ^ 2 ∂ν.toMeasure) ≤ C ∧
      (∫ σ, fullSample ν F n σ ^ 4 ∂ν.toMeasure) ≤ C := by
  obtain ⟨C,hC,h⟩ := exists_block_moment_bound he hβ hF
  refine ⟨C,hC,fun n => ?_⟩
  simpa only [blockSample_zero] using h n 0 (fun _ => 0)

theorem exists_coordinate_bound (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hF : PolynomialField.IsPolynomial F) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (∫ σ, ‖cellCoordinates n j (cellSignal n F (∫ τ, F (τ 0) ∂ν.toMeasure) σ)‖^2
        ∂ν.toMeasure) ≤ C := by
  obtain ⟨C,hC,h⟩ := exists_block_moment_bound he hβ hF
  let A := (Real.sqrt ((2 : ℝ)^j))^3
  have ha : 0 < A := by unfold A; positivity
  have hc : 0 < (Fintype.card (Cell j) : ℝ) := by rw [card_cell]; positivity
  refine ⟨(Fintype.card (Cell j) : ℝ) * (A^2 * C), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop j] with n hn
  have hi (b : Cell j) : Integrable (fun σ => A^2 * blockSample ν F n j b σ ^ 2) ν.toMeasure :=
    ((continuous_blockSample ν hF.continuous n j b).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _) |>.const_mul _
  simp_rw [EuclideanSpace.real_norm_sq_eq, cellCoordinates_signal ν F hn, mul_pow]
  rw [integral_finsetSum _ fun b _ => hi b]
  calc
    _ ≤ ∑ _b : Cell j, A^2 * C := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h n j b).1 (sq_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
