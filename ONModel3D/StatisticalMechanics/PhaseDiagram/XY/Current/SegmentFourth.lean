module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentSector
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceFoldSum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EscapeFold

/-! The finite two-layer comparison. The red fourth moment equals
the expectation of the binomial ratio under the balanced folded law.
The four connecting segments witnessed by its support give four
distinct exits before return in the original first-layer diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment

open Label MeasureTheory
open scoped Classical

variable {Λ T : Finset Site} {β : ℝ}

private theorem estimate_equiv {ι : Type} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [Countable ι] (μ : Measure ι) [IsFiniteMeasure μ] {D B U V : ι → Type}
    [∀ i, Fintype (D i)] [∀ i, Fintype (B i)] [∀ i, Fintype (U i)] [∀ i, Fintype (V i)]
    (d : ∀ i, Diagram (D i)) (p : ∀ i, (d i).Tip → Prop) (w : ι → ℝ)
    (e : ∀ i, B i ≃ (d i).Crossing (p i))
    (e₀ : ∀ i, U i ≃ (d i).Sector (p i) 0) (e₄ : ∀ i, V i ≃ (d i).Sector (p i) (-4))
    (hzero : ∀ i, μ.real {i} = ∑ _a : U i, w i)
    {c : ℝ} (hfour : HasSum (fun i => ∑ _a : V i, w i) c) :
    c = (∫ i, ratio (Fintype.card (B i)) ∂μ) ∧ c ≤ μ.real {i | 4 ≤ Fintype.card (B i)} := by
  simp_rw [fun i => Fintype.card_congr (e i)]
  refine Diagram.sector_estimate μ d p w ?_ (q := -4) (Or.inr rfl) ?_
  · exact fun i => (hzero i).trans ((e₀ i).sum_comp (fun _ => w i))
  · exact hfour.congr_fun fun i => ((e₄ i).sum_comp (fun _ => w i)).symm

theorem fold_estimate (hβ : 0 ≤ β) (hT : T ⊆ Λ) (x : ↥Λ) (hx : x.val ∉ T)
    (hall : ∀ z : ↥Λ, z ≠ x → z.val ∈ T) :
    (moment (plusLaw β Λ) (siteCharge x.val ^ 4)).re =
      (∫ i, ratio (Fintype.card (Link i)) ∂(foldBaseLaw hβ hT).toMeasure) ∧
    (moment (plusLaw β Λ) (siteCharge x.val ^ 4)).re ≤
      (foldBaseLaw hβ hT).toMeasure.real {i | 4 ≤ Fintype.card (Link i)} := by
  have : Countable (BoxShape Λ × (↥T → SitePair)) := inferInstance
  have : Countable (FoldBase Λ T) := inferInstance
  refine estimate_equiv (foldBaseLaw hβ hT).toMeasure
    (D := fun i => LayerHalf i.val.1.1) (B := fun i => Link i)
    (U := fun i => {a // FoldAccept hT i.val 0 0 a})
    (V := fun i => {a // FoldAccept hT i.val (Pi.single x 4) 0 a})
    layerDiagram (fun i => mark i true) (fun i => foldWeight β i.val)
    (fun _ => Equiv.refl _) ?_ (fun i => foldSectorEquiv i x hx hall 4)
    (foldBaseLaw_singleton hβ hT) (hasSum_foldWeight_site hβ hT x hx 4)
  intro i
  have e := foldSectorEquiv i x hx hall 0
  rw [Pi.single_zero,neg_zero] at e
  exact e

theorem four_le_escape (hβ : 0 ≤ β) (hT : T ⊆ Λ) (x : ↥Λ) (hx : x.val ∉ T)
    (hall : ∀ z : ↥Λ, z ≠ x → z.val ∈ T) :
    (moment (plusLaw β Λ) (siteCharge x.val ^ 4)).re ≤
      (decoratedLaw hβ Λ T hT).toMeasure.real {p | FourEscapes x (size p.1) p.2} := by
  refine (fold_estimate hβ hT x hx hall).2.trans ?_
  rw [← foldBaseLaw_first hβ hT (FourEscapes x)]
  exact measureReal_mono fun i hi => fourEscapes_of_link hT x hx hall i hi

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment
end
