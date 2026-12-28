module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Tag

/-! For true insertions on opposite sides only the two unlabelled
one-sided comparisons are needed. The angular plane classifier is
chosen from the preparations. Exterior observations may subsequently
be restored by the Gibbs kernel of a finite cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory
open StatisticalMechanics.Stiffness.Markov (lower upper)

variable {Γ ι : Type*} [Zero Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {l : Filter ι} {N : ι → ℕ} {a : ι → Fin 3} {c : ι → ℤ} {p : ι → Γ → Pair}
  {T E G J : ι → Set Site} {w : ProbabilityMeasure Γ} {A : ι → Finset Site}

theorem Opposite.compare (hp : Opposite l a c p) (hn : Tendsto N l atTop)
    (hw : ∀ k, 0 < w.toMeasure.real {k})
    (hd : ∀ᶠ i in l, Division (lower (a i) (c i)) (upper (a i) (c i)) (T i) (G i) (J i))
    (ha : Mutual l (fun i => T i ∩ lower (a i) (c i))
      (fun i => mix w (inserted p i)) (fun i => replaced (G i) (J i)))
    (hb : Mutual l (fun i => T i ∩ upper (a i) (c i))
      (fun i => mix w (inserted p i)) (fun i => replaced (G i) (J i))) :
    Mutual l T (fun i => mix w (inserted p i)) (fun i => replaced (G i) (J i)) := by
  obtain ⟨q,hq,hc,ht⟩ := hp.classify hn
  refine physical_join hn hd hw (Mutual.same ?_) hp.placed hq (.of_forall hc) ht ha hb
  exact .of_forall fun i X _ _ => congrArg (fun μ => ∫ σ, X σ ∂μ) (hp.zero i).symm

theorem Opposite.expand (hp : Opposite l a c p) (hn : Tendsto N l atTop)
    (hw : ∀ k, 0 < w.toMeasure.real {k})
    (hs : ∀ k, ∀ᶠ i in l, DependsOn (p i k).source (A i : Set Site))
    (he : ∀ᶠ i in l, E i ⊆ (A i : Set Site) ∪ G i ∧
      (rim (A i) : Set Site) ⊆ G i ∧ J i ⊆ (A i : Set Site) ∧ InteriorTable A E i ⊆ T i)
    (hd : ∀ᶠ i in l, Division (lower (a i) (c i)) (upper (a i) (c i)) (T i) (G i) (J i))
    (ha : Mutual l (fun i => T i ∩ lower (a i) (c i))
      (fun i => mix w (inserted p i)) (fun i => replaced (G i) (J i)))
    (hb : Mutual l (fun i => T i ∩ upper (a i) (c i))
      (fun i => mix w (inserted p i)) (fun i => replaced (G i) (J i))) :
    Mutual l E (fun i => mix w (inserted p i)) (fun i => replaced (G i) (J i)) := by
  have ht := (hp.compare hn hw hd ha hb).smaller (he.mono fun _ h => h.2.2.2)
  exact cube_comparison hn (fun k => ((hp.placed k).and (hs k)).mono
    fun _ hi => ⟨hi.1.1,hi.2⟩) (he.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩) ht.1 ht.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
