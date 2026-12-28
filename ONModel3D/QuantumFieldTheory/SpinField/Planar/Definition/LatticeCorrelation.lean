module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Foundation.FiniteDifference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.BondCurrent

/-! Real spacings for the XY field and its symmetry currents.
All lattice insertions are evaluated on the same spin configuration.
The finite difference acts on a whole insertion, keeping its width fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction

/-- A local lattice observable at a marked site, in physical units. -/
abbrev LatticeObservable (I : Type*) : Type _ :=
  Spacing → I → Site → SpinConfiguration 2 → ℝ

/-- Mixed expectation at the specified lattice sites, including the empty word. -/
def latticeCorrelation {I : Type*} (ν : ProbabilityMeasure (SpinConfiguration 2))
    (F : LatticeObservable I) (a : Spacing) {n : ℕ} (l : Fin n → I)
    (p : Fin n → Site) : ℝ :=
  ∫ σ, ∏ i, F a (l i) (p i) σ ∂ν.toMeasure

/-- On every compact set of mutually distinct centers the lattice
correlations and every fixed order of forward differences converge
locally uniformly as the positive real spacing goes to zero. -/
def HasLatticeCorrelations {I : Type*} (ν : ProbabilityMeasure (SpinConfiguration 2))
    (F : LatticeObservable I) (G : SeparatedKernel 2 I ℝ) : Prop :=
  ∀ n (l : Fin n → I) (D : List (Fin n × Fin 3)) (A : Set (Config 2 n)),
    IsCompact A → (∀ x ∈ A, Function.Injective x) →
      TendstoUniformlyOn (fun (a : Spacing) (x : Config 2 n) =>
        forwardDifferences (d := 2) a.val D (latticeCorrelation ν F a l)
          (Scaling.Collision.cell a ∘ x))
        (partialDerivatives D (G n l)) atBot A

/-- Polarized spin at a site, using the same normalization as the smeared field. -/
def spinValue (z : Spacing → Spacing) (a : Spacing) (v : Current.SpinVector)
    (p : Site) (σ : SpinConfiguration 2) : ℝ :=
  (z a).val * ∑ i, v i * (σ p).val i

/-- The physical bond current of X573. Its inverse temperature is already
included in the bond. The polarization contracts its spacetime index. -/
def Current.observable (z : Spacing → Spacing) : LatticeObservable Current.Label
  | a, .inl v, p, σ => spinValue z a v p σ
  | a, .inr (_, u), p, σ => a.val⁻¹ ^ 2 * ∑ i, u i * Current.bond betaChi i p σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar
end
