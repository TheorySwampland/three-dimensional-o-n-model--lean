module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Identity
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Prediction
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Scalar

/-! Signed bounds for the initial forecast and the difference of consecutive
forecasts at fixed interpolation time, in the notation of `centerstep/transfer.md`. -/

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
variable {a Z : ℝ}

theorem initial_le (ha : 0 < a) (hF : ∀ i, Integrable (fun x => F x i) μ)
    (hg : Measurable g) (hG : ∀ x i, |g x i| ≤ G) (s r : ℝ) (d : E)
    (hF0 : ∀ᵐ x ∂μ, 0 ≤ F x) (hv0 : ∀ᵐ x ∂μ, 0 ≤ (g ∘ encode r d) x)
    (hS : (∫ u, ∑ i, F (replica u.1 none) i *
      displacement (Linear.initial R a (orientation s)) s g
        (encode r (fun p => d p.2) u.1) (none, i) ∂law μ (initial R) 1) ≤ Z) :
    Real.sqrt (Fintype.card R : ℝ) * pairing μ F (g ∘ encode r d) 1 -
      (∫ x, ∑ i, F x i * (g ∘ encode r d) x i ∂μ) ≤ Z / a := by
  rw [integral_initial R a hF hg hG s r d] at hS
  exact initial_scalar ha (Linear.abs_orientation s) (original_product_nonneg hF0 hv0) hS

theorem increment_le (ha : 0 < a) (hσ : 0 < σ) (hF : ∀ i, Integrable (fun x => F x i) μ)
    (hg : Measurable g) (hG : ∀ x i, |g x i| ≤ G) (s r : ℝ) (d : E)
    (hF0 : ∀ᵐ x ∂μ, 0 ≤ F x) (hv0 : ∀ᵐ x ∂μ, 0 ≤ (g ∘ encode r d) x)
    (hZ : 0 ≤ Z)
    (hS : (∫ u, ∑ i, F (replica u.1 none) i *
      displacement (Linear.increment R a (orientation s)) s g
        (encode r (fun p => d p.2) u.1) (none, i) ∂law μ (increment R) σ) ≤ Z) :
    Real.sqrt (Fintype.card R : ℝ) *
        (pairing μ F (g ∘ encode r d) σ - pairing μ F (g ∘ encode r d) (2 * σ)) -
      4 * ((∫ x, ∑ i, F x i * (g ∘ encode r d) x i ∂μ) +
        pairing μ F (g ∘ encode r d) σ + pairing μ F (g ∘ encode r d) (2 * σ)) ≤
      4 * (Z / a) := by
  rw [integral_increment R a hσ hF hg hG s r d] at hS
  exact increment_scalar ha (Nat.cast_nonneg _) Linear.half_le_zeroScale
    (Linear.abs_orientation s) (original_product_nonneg hF0 hv0)
    (pairing_nonneg hF0 hv0 σ) (pairing_nonneg hF0 hv0 (2 * σ)) hZ hS

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
