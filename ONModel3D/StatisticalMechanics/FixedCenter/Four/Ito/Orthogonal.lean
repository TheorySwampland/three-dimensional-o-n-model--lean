module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Square
import Mathlib.Tactic

/-! The second moment of a sum of pairwise orthogonal observables is bounded
by the sum of the individual second moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open MeasureTheory Finset

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s : Finset I}
    {u : I → Ω → ℝ} {B : ℝ}

theorem SecondMoment.orthogonal [LinearOrder I]
    (h : ∀ i ∈ s, SecondMoment μ (u i) B)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i < j → (∫ x, u i x * u j x ∂μ) = 0) :
    SecondMoment μ (fun x => ∑ i ∈ s, u i x) ((s.card : ℝ) * B) := by
  have hi (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      Integrable (fun x => u i x * u j x) μ :=
    (h i hi).mem.integrable_mul (h j hj).mem
  have hs (i) (hi' : i ∈ s) : Integrable (fun x => ∑ j ∈ s, u i x * u j x) μ :=
    integrable_finsetSum s (hi i hi')
  refine ⟨memLp_finsetSum s (fun i hi => (h i hi).mem), ?_⟩
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ hs]
  refine (sum_le_sum (g := fun _ => B) fun i hit => ?_).trans_eq (by simp)
  rw [integral_finsetSum _ (hi i hit), sum_eq_single_of_mem i hit]
  · simpa only [sq] using (h i hit).le
  intro j hj hji
  rcases hji.lt_or_gt with he | he
  · simp_rw [mul_comm (u i _)]
    exact hp j hj i hit he
  exact hp i hit j hj he

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
