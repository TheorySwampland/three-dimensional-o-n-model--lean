module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Identity
import ONModel3D.StatisticalMechanics.GibbsLimit

/-! # From the free cube to the exterior of a ball

The inner wall comparison is used once. The subsequent update of
the entire ball preserves the full Gibbs law and contracts the moment.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open Stress.Fixed
open Stress.Fixed.Construction
open Displacement.Posterior
open Displacement.Report renaming wall → predictionWall
open StatisticalMechanics (integral_update_of_gibbs free_isGibbs)

variable {ν : State} {b m : ℕ} {C A R : ℝ} {X : Observable}

theorem full_sixth (hν : IsFreeBoundaryState betaChi ν) (hc : Costs b C A)
    (hm : b ≤ m) (hX : IsBoundedObservable X) (hs : DependsOn X (cubeWall m : Set Site)) :
    (∫ σ, |X σ|^6 ∂ν.toMeasure) ≤ C * normMoment m 6 X := by
  have hr : 0 < m := by have := hc.lower; omega
  have hw := WallGate.wall_bound hν hc.pos hr (hc.inner m hm) (x := fun _ : Fin 1 => 0)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
  have ht := hw (fun _ => magnitude 6 X) (fun _ => Displacement.Odd.bounded_pow hX 6)
    (fun _ _ _ h => congrArg (fun z : ℝ => |z|^6) (hs h))
  have he (σ : SpinConfiguration 2) :
      QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext x
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  simpa only [boxWord, Fin.prod_univ_one, he, pow_one, magnitude, abs_pow, abs_abs,
    normMoment] using ht

theorem contraction (hν : IsFreeBoundaryState betaChi ν) (hX : IsBoundedObservable X)
    (Λ : Finset Site) :
    (∫ σ, |gibbsAverage Λ X σ|^6 ∂ν.toMeasure) ≤ ∫ σ, |X σ|^6 ∂ν.toMeasure := by
  have hY := power_bounded hX (2*6)
  have h := integral_mono ((power_bounded (hX.gibbsAverage Λ) (2*6)).integrable ν)
    ((hY.gibbsAverage Λ).integrable ν) (power_gibbs (by decide : 2 ≤ 2*6) hX Λ)
  have he : (∫ σ, gibbsAverage Λ (power (2*6) X) σ ∂ν.toMeasure) =
      ∫ σ, power (2*6) X σ ∂ν.toMeasure :=
    (integral_update_of_gibbs (free_isGibbs hν) Λ (hY.integrable ν)).symm
  simpa only [power_twice] using h.trans_eq he

theorem transfer (hν : IsFreeBoundaryState betaChi ν) (hc : Costs b C A)
    (hm : b ≤ m) (hR : 2*(m:ℝ) < R) (hX : Local m X) :
    (∫ σ, |gibbsAverage (ball R) X σ|^6 ∂ν.toMeasure) ≤
      C * normMoment m 6 (predictionWall m X) := by
  have hr : 0 < m := by have := hc.lower; omega
  have hi : box (m-1) ⊆ ball R := (Cut.box_subset (Nat.sub_le m 1)).trans (box_subset_ball hR)
  have he := gibbsAverage_tower hi hX.bounded
  rw [← he]
  exact (contraction hν (hX.bounded.gibbsAverage _) _).trans
    (full_sixth hν hc hm (hX.bounded.gibbsAverage _)
      (wall_dependsOn hr hX.bounded.1 hX.depends))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment
end
