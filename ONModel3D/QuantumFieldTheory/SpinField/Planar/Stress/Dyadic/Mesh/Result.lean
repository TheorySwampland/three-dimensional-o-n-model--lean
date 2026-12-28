module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Realization

/-!
# The microscopic response from common-cutoff changes of root

Only local information is needed about the two net readings and
their update arrays. The gain, mirror and transfer estimates are
all applied to the same state and the same measured tensor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology
open NonGaussian Displacement

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Network}
    {α κ A C γ c H q K p a₀ a₁ C₀ C₁ : ℝ}

/-- The microscopic stress satisfies the response and cell estimates
on the entire integer mesh, simultaneously for both cubic types. -/
theorem RootBound.realization
    (hb : RootBound ν U (reportScale α κ) A C γ c H q)
    (hl : LocalBound ν U (reportScale α κ) A C K p)
    (hs : Parameters α κ) (hA : 0 ≤ A) (hC : 0 < C)
    (hγ : 1 < A * γ) (hc : 0 < c) (hH : 0 < H) (hq : 0 ≤ q)
    (hK : 0 < K) (hp : 0 ≤ p)
    (ho : OddGain ν a₀ C₀) (he : EvenGain ν a₁ C₁)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (h₀ : 0 < C₀) (h₁ : 0 < C₁)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) (hd : Shell.Detects ν) :
    let Q := physical U (reportScale α κ) A
    (∀ P, TrueResponse P (Response.projection Q P)) ∧
    CellMoment ν (reportScale α κ) Q ∧
    ∀ᶠ n in atTop, CubicTensor (Q n) ∧ ∀ σ, (Q n σ).trace = 0 := by
  have hh := reportScale_bound hs.alpha hs.kappa
  have hε := lt_min ha₀ ha₁
  obtain ⟨G, hG, hi⟩ := hb.increment hh hs.length hA hC hH ho he h₀ h₁
  obtain ⟨J, hJ, hm⟩ := hi.mirror hh hs.length hA hC hε hG hν ht
  exact hm.realization hl hs hA hC hK hp hε hγ hc hJ hq hν ht hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
