module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Separation

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology ContDiff

/-! A canonical contact insertion, with pointwise splitting used at separated
points and the integral of the split density used at coincidences. -/

/-- Once the overlapping integrals converge, local boundedness of the split
correlations for fixed polarizations suffices for all separated readings.
Tracelessness holds directly at every width. -/
theorem HasInsertionLimit.insertion {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ}
    (h : HasInsertionLimit G Δ B) (hs : HasPointSplitting G Δ B) (hb : HasSplitBound G Δ B) :
    IsStressInsertion G Δ B (splitInsertion G Δ B) where
  limit _ _ hf _ hA := h.limit hf hA
  separated _ _ hf _ hA hd := h.separated hs hb hf hA hd
  traceless _ f _ g _ := splitInsertion_traceless G Δ B f g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
