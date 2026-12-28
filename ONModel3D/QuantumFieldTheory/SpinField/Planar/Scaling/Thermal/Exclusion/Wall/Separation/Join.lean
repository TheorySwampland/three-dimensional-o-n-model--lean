module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.SliceMix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Cube

/-! One-sided comparisons suffice for the whole extended-plane
experiment. For each fixed normalized insertion the two closed
sides separate over the actual lattice plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory
open StatisticalMechanics.Stiffness.Markov (lower upper)

variable {Γ ι : Type*} [Zero Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {l : Filter ι} {E G J A B : ι → Set Site} {N : ι → ℕ}
  {w : ProbabilityMeasure Γ} {V : ι → Γ → ProbabilityMeasure Spin}
  {q : ι → Spin → Γ} {a : ι → Fin 3} {c : ι → ℤ} {p : ι → Γ → Pair}

theorem join (hn : Tendsto N l atTop)
    (hd : ∀ᶠ i in l, Division (A i) (B i) (E i) (G i) (J i))
    (hw : ∀ k, 0 < w.toMeasure.real {k})
    (h₀ : Mutual l E (fun _ => vacuum) (fun i => (V i 0).toMeasure))
    (hs : ∀ k, ∀ᶠ i in l, Side (A i) (B i) (E i) (V i k).toMeasure ∧
      Side (B i) (A i) (E i) (V i k).toMeasure)
    (hq : ∀ i, Measurable (q i)) (hc : ∀ᶠ i in l, DependsOn (q i) (A i ∩ B i))
    (ht : ∀ k, Sector l (fun i => (V i k).toMeasure) q k)
    (ha : Mutual l (fun i => E i ∩ A i)
      (fun i => mix w (V i)) (fun i => replaced (G i) (J i)))
    (hb : Mutual l (fun i => E i ∩ B i)
      (fun i => mix w (V i)) (fun i => replaced (G i) (J i))) :
    Mutual l E (fun i => mix w (V i)) (fun i => replaced (G i) (J i)) ∧
      ∀ k, Mutual l E (fun i => (V i k).toMeasure)
        (fun i => (replaced (G i) (J i)).restrict {σ | q i σ = k}) := by
  have h₁ := hd.mono fun i hi => Set.subset_inter hi.plane Set.inter_subset_left
  have h₂ := hd.mono fun i hi => Set.subset_inter hi.plane Set.inter_subset_right
  refine ordinary_section hn hd hq hc hw h₀ (ha.1.smaller h₁) fun k => ?_
  refine join_sides hd (level_reads hq hc k) (hs k) ?_ ?_
  · exact ha.slice hn hq ((hc.and h₁).mono fun _ h => h.1.mono h.2) (hw k) ht
  exact hb.slice hn hq ((hc.and h₂).mono fun _ h => h.1.mono h.2) (hw k) ht

theorem physical_join (hn : Tendsto N l atTop)
    (hd : ∀ᶠ i in l, Division (lower (a i) (c i)) (upper (a i) (c i)) (E i) (G i) (J i))
    (hw : ∀ k, 0 < w.toMeasure.real {k})
    (h₀ : Mutual l E (fun _ => vacuum) (fun i => (inserted p i 0).toMeasure))
    (hp : ∀ k, ∀ᶠ i in l, fieldMeasure (p i k) ≠ 0 ∧
      Placed (lower (a i) (c i)) (upper (a i) (c i)) (fieldMeasure (p i k)).toMeasure)
    (hq : ∀ i, Measurable (q i))
    (hc : ∀ᶠ i in l, DependsOn (q i) (lower (a i) (c i) ∩ upper (a i) (c i)))
    (ht : ∀ k, Sector l (fun i => (inserted p i k).toMeasure) q k)
    (ha : Mutual l (fun i => E i ∩ lower (a i) (c i))
      (fun i => mix w (inserted p i)) (fun i => replaced (G i) (J i)))
    (hb : Mutual l (fun i => E i ∩ upper (a i) (c i))
      (fun i => mix w (inserted p i)) (fun i => replaced (G i) (J i))) :
    Mutual l E (fun i => mix w (inserted p i)) (fun i => replaced (G i) (J i)) :=
  (join hn hd hw h₀ (fun k => (hp k).mono fun i hi => physical_sides (E i) hi.1 hi.2)
    hq hc ht ha hb).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
