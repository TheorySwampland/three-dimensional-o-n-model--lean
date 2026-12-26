module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Noise.Gaussian
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Marginal

/-! Absolute exponential moments of the standardized Gaussian residuals of
all replicas. Only the individual replica-reading marginals are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Noise

open MeasureTheory Replica
open Real (exp)

variable {V R : Type} [Fintype V] [Fintype R] {σ : ℝ}
local notation "E" => (V → ℝ)

/-- A common error term for the initial and incremental experiments. -/
def total (b : R → Bool) (σ : ℝ) (u : Sample R V) : ℝ :=
  ∑ c : Option R, ∑ i : V, exp |(u.1 (c, i) - reading b u.2 c i) / scale b σ c|

theorem total_nonneg (b : R → Bool) (σ : ℝ) (u : Sample R V) : 0 ≤ total b σ u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem entry_bound (μ : Measure E) [IsProbabilityMeasure μ] (b : R → Bool)
    (hσ : 0 < σ) (c : Option R) (i : V) :
    Integrable (fun u => exp |(u.1 (c, i) - reading b u.2 c i) / scale b σ c|) (law μ b σ) ∧
    (∫ u, exp |(u.1 (c, i) - reading b u.2 c i) / scale b σ c| ∂law μ b σ) ≤
      2 * exp (1 / 2) :=
  bound_map (F := fun u : E × E => exp |(u.1 i - u.2 i) / scale b σ c|)
    (measurable_pair b c) (map_pair_direct μ b hσ c) (direct_bound μ (scale_pos b hσ c) i)

theorem total_bound (μ : Measure E) [IsProbabilityMeasure μ] (b : R → Bool)
    (hσ : 0 < σ) :
    Integrable (total b σ) (law μ b σ) ∧
    (∫ u, total b σ u ∂law μ b σ) ≤
      2 * exp (1 / 2) * Fintype.card (Option R) * Fintype.card V := by
  have he := entry_bound μ b hσ
  have hi (c : Option R) := integrable_finsetSum Finset.univ fun i _ => (he c i).1
  refine ⟨integrable_finsetSum _ (fun c _ => hi c), ?_⟩
  unfold total
  rw [integral_finsetSum _ (fun c _ => hi c)]
  calc
    _ ≤ ∑ _ : Option R, ∑ _ : V, 2 * exp (1 / 2) := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [integral_finsetSum _ (fun i _ => (he c i).1)]
      exact Finset.sum_le_sum fun i _ => (he c i).2
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Noise
