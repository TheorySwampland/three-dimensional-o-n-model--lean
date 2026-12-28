module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Tail.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarMoment

/-!
# From the terminal sign sum to the planar spin integral

All amplitudes outside the unresolved set are raised to one. The first
coordinate there is a prescribed sign, and the second coordinate
vanishes. Summing over the unused signs gives the same multiplicity
as in the unrestricted planar sign decomposition.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Tail

open Critical.AxialComparison StatisticalMechanics.PhaseDiagram MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped unitInterval

variable {V E : Type} [DecidableEq V] (M : Finset V) (τ : V → Bool)

def pinnedCoords (p : (V → ℝ) × (V → ℝ)) : (V → ℝ) × (V → ℝ) :=
  (fun i => if i ∈ M then p.1 i else sign (τ i),
   fun i => if i ∈ M then p.2 i else 0)

theorem continuous_pinnedCoords : Continuous (pinnedCoords M τ) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · by_cases hi : i ∈ M
    · simp only [ite_eq_left hi]
      exact (continuous_apply i).comp continuous_fst
    · simp only [ite_eq_right hi]
      exact continuous_const
  · by_cases hi : i ∈ M
    · simp only [ite_eq_left hi]
      exact (continuous_apply i).comp continuous_snd
    · simp only [ite_eq_right hi]
      exact continuous_const

theorem pinnedCoords_signed (u : V → I) (c d : V → Bool) :
    pinnedCoords M τ (signedPair u c d) = signedPair (put M 1 u) (signPut M τ c) d := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · by_cases hi : i ∈ M <;>
      simp [pinnedCoords, signedPair, signedCoordinate, radius, put, signPut, hi]
  · by_cases hi : i ∈ M <;>
      simp [pinnedCoords, signedPair, signedCoordinate, radius, put, otherBlock, hi]

variable [Fintype V] [Fintype E] (x y : E → V) (K : E → ℝ)

theorem sum_pinnedCoords (u : V → I) :
    (∑ c, ∑ d, planarWeight x y K (pinnedCoords M τ (signedPair u c d))) =
      profile x y K K M 1 τ u := by
  simp only [pinnedCoords_signed, planarWeight_signed, ← Finset.mul_sum, sum_signWeight,
    ← Finset.sum_mul, profile, pinZ]
  rw [mul_comm]

theorem integral_profile :
    (∫ u, profile x y K K M 1 τ u ∂Measure.pi fun _ => amplitudePrior) =
      signCount V * ∫ η, planarWeight x y K (pinnedCoords M τ (planarCoords η))
        ∂spinProduct 2 V := by
  have hc : Continuous (planarWeight x y K) := by unfold planarWeight; fun_prop
  have hd : Continuous (fun p => planarWeight x y K (pinnedCoords M τ p)) :=
    hc.comp (continuous_pinnedCoords M τ)
  rw [integral_planar_average hd]
  exact integral_congr_ae (.of_forall fun u => (sum_pinnedCoords M τ x y K u).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Tail
end
