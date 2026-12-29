module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Local
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Half-integer moment orders for a Gibbs update
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Posterior
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}

open StatisticalMechanics (updateLaw)
open Detect.Gap.Report (integral_free_update)

theorem power_gibbs (hk : 2 ≤ k) (hX : IsBoundedObservable X)
    (Λ : Finset Site) (ω : SpinConfiguration 2) :
    power k (gibbsAverage β Λ X) ω ≤ gibbsAverage β Λ (power k X) ω :=
  power_mean hk hX (updateLaw β Λ ω)

theorem observable_update (hs : 0 < s) (hX : IsBoundedObservable X)
    (hH : IsBoundedObservable H) (he : DependsOn H (cubeWall s : Set Site)) :
    (∫ ω, Report.wall β s X ω * H ω ∂(freeCube β s).toMeasure) =
      ∫ ω, X ω * H ω ∂(freeCube β s).toMeasure := by
  exact (integral_free_update (freeCube_interior hs (Nat.sub_le s 1)) hX hH
    (he.mono fun _ hx => (Finset.mem_sdiff.mp hx).2)).symm

theorem power_wall (hk : 2 ≤ k) (hs : 0 < s) (hX : IsBoundedObservable X)
    (hH : IsBoundedObservable H) (he : DependsOn H (cubeWall s : Set Site)) (hn : ∀ ω, 0 ≤ H ω) :
    (∫ ω, power k (Report.wall β s X) ω * H ω ∂(freeCube β s).toMeasure) ≤
      ∫ ω, power k X ω * H ω ∂(freeCube β s).toMeasure := by
  rw [← observable_update hs (power_bounded hX k) hH he]
  exact integral_mono (((power_bounded ((bounded_update hX) _) k).mul hH).integrable _)
    ((((bounded_update (power_bounded hX k)) _).mul hH).integrable _)
    fun ω => mul_le_mul_of_nonneg_right (power_gibbs hk hX _ ω) (hn ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Posterior
end
