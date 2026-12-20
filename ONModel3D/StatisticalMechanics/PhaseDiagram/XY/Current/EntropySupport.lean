module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyInterface

/-! Simultaneous finite changes. A full-measure property of the entire
configuration is inherited by every supported replacement, outside a
single null set for the countable family of blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open MeasureTheory ProbabilityTheory

/-- For block `i`, split a configuration into exterior and interior by
`d i` and reassemble it by `a i`. Reconstruction is needed only almost
surely. A replacement can be any atom of positive conditional mass. -/
theorem ae_all_replacements {ι Ω : Type*} [Countable ι] [MeasurableSpace Ω]
    {E Y : ι → Type*} [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSpace (Y i)]
    [∀ i, Countable (Y i)] (P : Measure Ω) [IsFiniteMeasure P]
    (d : ∀ i, Ω → E i × Y i) (a : ∀ i, E i × Y i → Ω)
    (hd : ∀ i, Measurable (d i)) (ha : ∀ i, Measurable (a i))
    (he : ∀ i, a i ∘ d i =ᵐ[P] id)
    (K : ∀ i, Kernel (E i) (Y i)) [∀ i, IsMarkovKernel (K i)]
    (hk : ∀ i, localKL (P.map (d i)) (K i) = 0)
    {A : Ω → Prop} (hA : ∀ᵐ ω ∂P, A ω) :
    ∀ᵐ ω ∂P, ∀ i y, K i (d i ω).1 {y} ≠ 0 → A (a i ((d i ω).1,y)) := by
  apply ae_all_iff.mpr
  intro i
  have hw : ∀ᵐ ω ∂(P.map (d i)).map (a i), A ω := by
    rwa [Measure.map_map (ha i) (hd i),Measure.map_congr (he i),Measure.map_id]
  have hp : ∀ᵐ p ∂P.map (d i), A (a i p) := ae_of_ae_map (ha i).aemeasurable hw
  exact ae_of_ae_map (hd i).aemeasurable (ae_replacement_of_localKL_eq_zero (hk i) hp)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
