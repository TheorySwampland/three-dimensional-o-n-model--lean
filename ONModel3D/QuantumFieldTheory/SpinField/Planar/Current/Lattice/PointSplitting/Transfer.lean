module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Middle

/-!
# Quadratic transfer in the determinant sector

A bounded local reading with the determinant character, odd under a lattice
inversion, loses two powers of the radius. The center of the inversion can
be half-integral. The bound starts from the prediction at any large radius
which contains the support.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress.Fixed

/-- S20 (3) with one constant for all readings and all pairs of radii. -/
def QuadraticTransfer : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ X : Observable, IsBoundedObservable X →
    DependsOn X (box r : Set Site) → Determinant X →
    (∃ ζ ∈ box r, ∀ σ : SpinConfiguration 2,
      X (σ ∘ Neg.neg) = -X (QFTInfra.Lattice.MaximalCorrelation.translate ζ σ)) →
    ∀ L : ℕ, r ≤ L → (L : ℝ) ^ 2 * prediction X L ≤ C * ((r : ℝ) ^ 2 * prediction X r)

/-- The residual of a pair satisfies all symmetry conditions. -/
theorem QuadraticTransfer.residual (h : QuadraticTransfer) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site)
      (t : Point 2) (r : ℕ), N ≤ r → reach ξ + 1 ≤ r → ∀ L : ℕ, r ≤ L →
        (L : ℝ) ^ 2 * prediction (residual ν ξ t) L ≤
          C * ((r : ℝ) ^ 2 * prediction (residual ν ξ t) r) := by
  obtain ⟨C, hC, N, hN⟩ := h
  refine ⟨C, hC, N, fun ν ξ t r hr hξ L hL => ?_⟩
  refine hN r hr _ (residual_bounded ν ξ t)
    ((residual_local ν ξ t).mono (Finset.coe_subset.mpr (Cut.box_subset hξ)))
    (residual_determinant ν ξ t) ⟨-ξ, ?_, residual_reflect ν ξ t⟩ L hL
  refine mem_box_norm.mpr ?_
  rw [norm_neg]
  exact mem_box_norm.mp (Cut.box_subset (by omega) (mem_reach ξ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
