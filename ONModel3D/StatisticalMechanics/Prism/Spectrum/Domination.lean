module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Observable
public import Mathlib.Analysis.Real.Sqrt

/-! Domination of a real insertion by the two transfer energies.
This is the form of the operator norm estimate needed on the cyclic
subspace in prism/layer.md, lines 41–57. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open Filter MeasureTheory
open scoped Topology

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X)

structure Dominated (D : C(X × X,ℝ)) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  bound : ∀ f g : C(X,ℝ), ‖A.observable D f g‖ ≤
    K * Real.sqrt (A.pairing f (A.evolve f)) * Real.sqrt (A.pairing g (A.evolve g))

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
