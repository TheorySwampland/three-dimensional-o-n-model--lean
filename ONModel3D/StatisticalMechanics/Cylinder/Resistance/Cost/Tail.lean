module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost.Cover
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Square integrability of the local comparison cost. The failure
probability has rate `16 Z`. Squaring the next price leaves rate
`8 Z` for the convergent series. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost

open MeasureTheory Filter
open scoped Topology

variable {Z C A : ℝ}

private theorem exponent (Z C A : ℝ) (n : ℕ) :
    (C * Real.exp (4*Z*((n+1:ℕ):ℝ)))^2 * (A * Real.exp (-(16*Z*n))) =
      C^2 * A * Real.exp (8*Z) * Real.exp (-(8*Z))^n := by
  rw [mul_pow,← Real.exp_natCast_mul,← Real.exp_natCast_mul]
  have he : (↑(2:ℕ):ℝ) * (4*Z*((n+1:ℕ):ℝ)) + -(16*Z*n) =
      8*Z + n * -(8*Z) := by
    push_cast
    ring
  rw [mul_assoc (C^2 * A),← Real.exp_add,← he,Real.exp_add]
  ring

private theorem eventually_good {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : Ω → ℕ → Prop} (hZ : 0 < Z)
    (ht : ∀ n : ℕ, μ.real {σ | ¬ G σ n} ≤ A * Real.exp (-(16*Z*n))) :
    ∀ᵐ σ ∂μ, ∃ n, G σ n := by
  have he : Real.exp (-(16*Z)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le he).const_mul A
  rw [mul_zero] at hs
  rw [ae_iff,← measureReal_eq_zero_iff]
  refine le_antisymm (ge_of_tendsto hs (.of_forall fun n => ?_)) measureReal_nonneg
  have hsub : {σ | ¬ ∃ k, G σ k} ⊆ {σ | ¬ G σ n} := fun _ hσ h => hσ ⟨n,h⟩
  refine (measureReal_mono hsub).trans ((ht n).trans_eq ?_)
  rw [← Real.exp_natCast_mul]
  congr 2
  ring

theorem tail (hZ : 0 < Z) (hC : 0 < C) (hA : 0 < A) :
    ∃ K > (0:ℝ), ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (G : Ω → ℕ → Prop), (∀ n, MeasurableSet {σ | G σ n}) →
      (∀ n : ℕ, μ.real {σ | ¬ G σ n} ≤ A * Real.exp (-(16*Z*n))) →
      ∃ D : Ω → ℝ, (∀ σ, 0 < D σ) ∧ Measurable D ∧
        Integrable (fun σ => D σ ^ 2) μ ∧ (∫ σ, D σ ^ 2 ∂μ) ≤ K ∧
        ∀ᵐ σ ∂μ, ∃ n, G σ n ∧ C * Real.exp (4*Z*n) ≤ D σ := by
  let f (n : ℕ) := C * Real.exp (4*Z*n)
  let b (n : ℕ) := C^2 * A * Real.exp (8*Z) * Real.exp (-(8*Z))^n
  have hf : 0 < f 0 := mul_pos hC (Real.exp_pos _)
  have hb (n) : 0 ≤ b n := by unfold b; positivity
  have he : Real.exp (-(8*Z)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have hs : Summable b :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le he).mul_left _
  refine ⟨f 0 ^ 2 + ∑' n, b n,add_pos_of_pos_of_nonneg (sq_pos_of_pos hf) (tsum_nonneg hb),?_⟩
  intro Ω _ μ _ G hm ht
  exact cover hf hm (eventually_good hZ ht) hs fun n =>
    (mul_le_mul_of_nonneg_left (ht n) (sq_nonneg _)).trans_eq (exponent Z C A n)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost
