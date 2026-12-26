module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Contribution
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Replica

/-! Exact signed integral of the original displacement for each of the
two matrices in the replica argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat
open Linear (replica orientation displacement)
open Coordinate (encode)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => (ι → ℝ)
variable {σ : ℝ} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
variable {F g : (ι → ℝ) → ι → ℝ} {G : ℝ}
variable (R : Type) [Fintype R] [Nonempty R] [DecidableEq R]

theorem integral_initial (a : ℝ) (hF : ∀ i, Integrable (fun x => F x i) μ)
    (hg : Measurable g) (hG : ∀ x i, |g x i| ≤ G) (s r : ℝ) (d : E) :
    (∫ u, ∑ i, F (replica u.1 none) i *
      displacement (Linear.initial R a (orientation s)) s g
        (encode r (fun p => d p.2) u.1) (none, i) ∂law μ (initial R) 1) =
      a * Real.sqrt (Fintype.card R : ℝ) * pairing μ F (g ∘ encode r d) 1 -
        a * orientation s * (∫ x, ∑ i, F x i * (g ∘ encode r d) x i ∂μ) := by
  rw [displacement_profile _ zero_lt_one hF _ s hg hG r d,
    Linear.initial_none _ (Linear.orientation_sq s)]
  simp only [profile, scale_initial, Linear.average_const]

theorem integral_increment (a : ℝ) (hσ : 0 < σ) (hF : ∀ i, Integrable (fun x => F x i) μ)
    (hg : Measurable g) (hG : ∀ x i, |g x i| ≤ G) (s r : ℝ) (d : E) :
    (∫ u, ∑ i, F (replica u.1 none) i *
      displacement (Linear.increment R a (orientation s)) s g
        (encode r (fun p => d p.2) u.1) (none, i) ∂law μ (increment R) σ) =
      a * Linear.zeroScale R * Real.sqrt ((Fintype.card R : ℝ) / 2) *
        (pairing μ F (g ∘ encode r d) σ - pairing μ F (g ∘ encode r d) (2 * σ)) -
      a * orientation s * ((∫ x, ∑ i, F x i * (g ∘ encode r d) x i ∂μ) -
        ((∫ x, ∑ i, F x i * (g ∘ encode r d) x i ∂μ) +
          Fintype.card R * pairing μ F (g ∘ encode r d) σ +
          Fintype.card R * pairing μ F (g ∘ encode r d) (2 * σ)) /
          (2 * Fintype.card R + 1)) := by
  rw [displacement_profile _ hσ hF _ s hg hG r d,
    Linear.increment_none _ (Linear.orientation_sq s), Linear.average_option_sum]
  simp only [profile, scale_inl, scale_inr, Linear.average_const]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
