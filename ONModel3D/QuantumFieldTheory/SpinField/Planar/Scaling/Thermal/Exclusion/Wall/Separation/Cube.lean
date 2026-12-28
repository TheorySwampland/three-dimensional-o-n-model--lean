module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Expand

/-! Keep an arbitrary collection of exterior angles. For positive
pairs inserted inside the cube, the comparison need only be proved
on the interior planar observation and the rim. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter

variable {ι Γ : Type*} [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {l : Filter ι} {A : ι → Finset Site} {E G J : ι → Set Site} {N : ι → ℕ}
  {w : ProbabilityMeasure Γ} {p : ι → Γ → Pair}

def inserted (p : ι → Γ → Pair) (i : ι) (k : Γ) :=
  normalizedLaw (fieldMeasure (p i k))

theorem ExteriorStable.inserted (w : ProbabilityMeasure Γ) (E : ι → Set Site)
    (hp : ∀ k, ∀ᶠ i in l, fieldMeasure (p i k) ≠ 0 ∧
      DependsOn (p i k).source (A i : Set Site)) :
    ExteriorStable l A E (fun i => mix w (Patch.inserted p i)) := by
  refine ExteriorStable.mixture _ (fun k => ExteriorStable.of_law ?_)
  exact (hp k).mono fun _ h => (ExteriorLaw.insert h.2).normalized h.1

theorem cube_comparison (hn : Tendsto N l atTop)
    (hp : ∀ k, ∀ᶠ i in l, fieldMeasure (p i k) ≠ 0 ∧
      DependsOn (p i k).source (A i : Set Site))
    (he : ∀ᶠ i in l, E i ⊆ (A i : Set Site) ∪ G i ∧
      (rim (A i) : Set Site) ⊆ G i ∧ J i ⊆ (A i : Set Site))
    (ha : Dominates l (InteriorTable A E)
      (fun i => mix w (inserted p i)) (fun i => replaced (G i) (J i)))
    (hb : Dominates l (InteriorTable A E)
      (fun i => replaced (G i) (J i)) (fun i => mix w (inserted p i))) :
    Dominates l E (fun i => mix w (inserted p i)) (fun i => replaced (G i) (J i)) ∧
      Dominates l E (fun i => replaced (G i) (J i)) (fun i => mix w (inserted p i)) := by
  have hv := ExteriorStable.inserted w E hp
  have ht : ExteriorStable l A E (fun i => replaced (G i) (J i)) :=
    ExteriorStable.of_law (he.mono fun _ h => ExteriorLaw.redraw h.1 h.2.1 h.2.2)
  exact ⟨ha.expand hn hv ht,hb.expand hn ht hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
