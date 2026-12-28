module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition

/-! # Real magnetic point readings along arbitrary vanishing meshes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

/-- The point reading uses one factor of the given magnetic unit per real component.
The integer representatives may move with the spacing. -/
def HasSpinKernelLimit (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (K : Kernel 2) (n : ℕ) : Prop :=
  ∀ (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
    ∀ (a : ℕ → Spacing), Vanishing a → ∀ x : ℕ → Fin n → Site,
      Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y) →
        Tendsto (fun k => (z (a k)).val ^ n * spinMoment ν l (x k)) atTop (𝓝 (K n l y))

/-- It suffices for several normalization measurements to use exact lattice
representatives of a fixed tuple of distinct physical centers. -/
theorem HasSpinKernelLimit.fixed {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {z : Spacing → Spacing} {K : Kernel 2} {n : ℕ} (h : HasSpinKernelLimit ν z K n)
    (l : Fin n → Fin 2) {y : Config 2 n} (hy : Function.Injective y)
    {a : ℕ → Spacing} (ha : Vanishing a) {x : ℕ → Fin n → Site}
    (hx : ∀ k, position (a k) ∘ x k = y) :
    Tendsto (fun k => (z (a k)).val ^ n * spinMoment ν l (x k)) atTop (𝓝 (K n l y)) :=
  h l y hy a ha x (tendsto_const_nhds.congr fun k => (hx k).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
