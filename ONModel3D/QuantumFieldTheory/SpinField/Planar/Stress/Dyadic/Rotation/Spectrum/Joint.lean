module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Definition

/-! # Joint energy and momentum data of the untruncated layer -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Grid.Law} {t : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]


/-- The coordinate λ is the one-step transfer itself, including its
possible zero spectrum. The characters use all integer displacements,
discarding the selected time component. -/
structure Joint (L : Layer ν t H) (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] where
  level : C(K, ℝ)
  chi : Site → C(K, ℂ)
  level_nonneg : ∀ z, 0 ≤ level z
  level_le : ∀ z, level z ≤ 1
  chi_zero : ∀ z, chi 0 z = 1
  chi_add : ∀ v w z, chi (v + w) z = chi v z * chi w z
  chi_neg : ∀ v z, chi (-v) z = conj (chi v z)
  chi_norm : ∀ v z, ‖chi v z‖ = 1
  chi_update : ∀ v z, chi (Function.update v t 0) z = chi v z
  rep : C(K, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)
  faithful : Function.Injective rep
  transfer : rep ⟨fun z => (level z : ℂ), Complex.continuous_ofReal.comp level.continuous⟩ = L.T
  shift : ∀ v, rep (chi v) = L.U v
  μ : H → Measure K
  finite : ∀ v, IsFiniteMeasure (μ v)
  integral : ∀ v (f : C(K, ℂ)), (∫ z, f z ∂μ v) = ⟪v, rep f v⟫_ℂ
  moment : ∀ (v : H) (n : ℕ) (x : Site),
    (∫ z, (level z : ℂ) ^ n * chi x z ∂μ v) = ⟪v, (L.T ^ n * L.U x) v⟫_ℂ
  support : ∀ {s : Set K}, IsClosed s →
    (∀ w, ∀ᵐ z ∂μ (L.V w), z ∈ s) → ∀ z, z ∈ s

attribute [instance] Joint.finite

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Spectrum
end
