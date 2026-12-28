module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Scalar

/-!
# The separated pair test for internal singlets

The residual constant is tested against every fixed number of magnetic
legs, including the empty word. The two source locations and every
limiting magnetic location are required to be distinct.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh)
open scoped Topology

/-- Internal orthogonal invariance on the original lattice at every mesh. -/
def PointSource.Singlet {n : ℕ → ℕ} (V : PointSource n) : Prop :=
  ∀ j, IsScalarProbe (V.X j)

def PairFactor (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    {n : ℕ → ℕ} (U V : PointSource n) (x : ℕ → Site) (y : Point 2) (c : ℝ) : Prop :=
  ∀ (m : ℕ) (l : Fin m → Fin 2) (ζ : Config 2 m), Function.Injective ζ →
    (∀ i, ζ i ≠ 0) → (∀ i, ζ i ≠ y) → ∀ ξ : ℕ → Fin m → Site,
    Tendsto (fun j => position (mesh (n j)) ∘ ξ j) atTop (𝓝 ζ) →
      Tendsto (fun j =>
        (∫ σ, U.X j σ * V.X j (QFTInfra.Lattice.MaximalCorrelation.translate (x j) σ) *
          spinWord z (mesh (n j)) l (ξ j) σ ∂ν.toMeasure) -
        c * ∫ σ, spinWord z (mesh (n j)) l (ξ j) σ ∂ν.toMeasure) atTop (𝓝 0)

def PairTest (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing) : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ U V : PointSource n,
    U.Degree 3 → V.Degree 3 → U.Singlet → V.Singlet → U.Invisible ν (magneticTests z) →
    ∀ (x : ℕ → Site) (y : Point 2), y ≠ 0 →
    Tendsto (fun j => position (mesh (n j)) (x j)) atTop (𝓝 y) →
    ∀ c : ℝ, PairFactor ν z U V x y c → c = 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
