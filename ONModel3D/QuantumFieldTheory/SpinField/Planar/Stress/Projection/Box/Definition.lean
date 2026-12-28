module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall

/-!
# Lattice walls and separated products

The wall of the radius-`r` cube is sampled under the free law in the
radius-`4r` cube. Deletion is used only to compare the actual joint law
of these walls to the product of those free marginals.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- Strictly positive separation of the enlarged lattice cubes. -/
def Apart {n : ℕ} (x : Fin n → Site) (r : ℕ) : Prop :=
  Pairwise fun i j => 16 * (r : ℝ) < dist (x i) (x j)

/-- The one-site-thick outer layer of the closed cube. -/
def cubeWall (r : ℕ) : Finset Site := box r \ box (r - 1)

/-- Product of observables translated to the prescribed lattice centers. -/
def boxWord {n : ℕ} (x : Fin n → Site) (X : Fin n → Observable) : Observable :=
  fun σ => ∏ i, X i (QFTInfra.Lattice.MaximalCorrelation.translate (x i) σ)

/-- Joint wall comparison for a fixed number of mutually separated cubes.
The constant is uniform in all bounded Borel functions of those walls. -/
def WallBound (ν : ProbabilityMeasure (SpinConfiguration 2)) {n : ℕ}
    (x : Fin n → Site) (r : ℕ) (C : ℝ) : Prop :=
  ∀ F : Fin n → Observable, (∀ i, IsBoundedObservable (F i)) →
    (∀ i, DependsOn (F i) (cubeWall r : Set Site)) →
      (∫ σ, |boxWord x F σ| ∂ν.toMeasure) ≤
        C * ∏ i, ∫ σ, |F i σ| ∂(freeCube r).toMeasure

def WallComparison (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ x : Fin n → Site,
    Apart x r → WallBound ν x r C

/-- A wall and an exterior observable after cutting the radius-`4r` cube.
The exterior probability may depend on the center and radius. -/
def ExteriorWallBound (ν out : ProbabilityMeasure (SpinConfiguration 2)) (x : Site)
    (r : ℕ) (C : ℝ) : Prop :=
  ∀ F H : Observable, IsBoundedObservable F → DependsOn F (cubeWall r : Set Site) →
    IsBoundedObservable H → DependsOn H {u | u - x ∉ box (8 * r)} →
      (∫ σ, |F (QFTInfra.Lattice.MaximalCorrelation.translate x σ)| * |H σ| ∂ν.toMeasure) ≤
        C * (∫ σ, |F σ| ∂(freeCube r).toMeasure) * ∫ σ, |H σ| ∂out.toMeasure

/-- Moving-center prediction comparison at a common positive physical radius.
The local functions may depend on the mesh index. -/
def BoxComparison (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : ℕ → Spacing) : Prop :=
  ∀ (n : ℕ) (x : ℕ → Fin n → Site) (y : Config 2 n), Function.Injective y →
    Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y) →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ (p : ℕ → ℕ) (C : ℝ), 0 < C ∧
      Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ) ∧
      ∀ᶠ k in atTop, ∀ X : Fin n → Observable, (∀ i, IsBoundedObservable (X i)) →
        (∀ i, DependsOn (X i) (box (p k) : Set Site)) →
          |∫ σ, ∏ i, X i (QFTInfra.Lattice.MaximalCorrelation.translate (x k i) σ) ∂ν.toMeasure| ≤
            C * ∏ i, prediction (X i) (p k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
