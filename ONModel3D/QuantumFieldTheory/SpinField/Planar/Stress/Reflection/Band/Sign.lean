module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Mixed

/-! # Sign comparison for all end records and all common interior weakenings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology unitInterval

namespace Sign

variable {Ω S T : Finset Site}

theorem model_nonneg (M : Model Ω S T) (p : ↥Ω → ℝ)
    (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) (a b : ↥Ω) :
    0 ≤ ∫ u, M.partition p u * M.pair p i a b u ∂reference 2 Ω := by
  refine integral_nonneg fun u => mul_nonneg ?_ ?_
  · exact Finset.prod_nonneg fun _ _ => (signPartition_pos _ _ _ _).le
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => radius_nonneg _ _)
    (sign_expectation_nonneg _ (bondStrength_nonneg _ _ (coupling_nonneg M hp i) _) _)

end Sign

/-- The comparison is uniform in the prescribed endpoint components
and in all vertex attenuation factors. -/
theorem onePair {Ω S T : Finset Site} {δ : ℝ} (_hs : S ⊆ Ω) (_ht : T ⊆ Ω)
    (hd : Disjoint S T) (hc : Construction.WallGate.Angle.UniformCross Ω S T δ) :
    OnePair Ω S T (2 * δ) := by
  intro M p hp i a b ha hb
  fin_cases i
  · exact Sign.spin_bound (j := 1) M hp hd hc ha hb (by decide)
  · exact Sign.spin_bound (j := 0) M hp hd hc ha hb (by decide)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
