module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Pieces

/-! Equivalence of an unlabelled refilling with the mixture follows
from individual branch comparisons and a single unlabelled estimate
on the common plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory
open scoped Topology

variable {ι Γ : Type*} {l : Filter ι} {A B D E G J : ι → Set Site} {N : ι → ℕ}
  {μ ν : ι → Measure Spin} {C : ι → Set Spin} {q : ι → Spin → Γ}

theorem Dominates.mask (h : Dominates l E μ ν) (hc : ∀ᶠ i in l, Reads (E i) (C i)) :
    Dominates l E (fun i => (μ i).restrict (C i)) (fun i => (ν i).restrict (C i)) := by
  intro ε hε
  obtain ⟨δ,hδ,ht⟩ := h _ hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [ht,hc] with i hi hi' X hx hd hX
  rw [← integral_indicator hi'.1] at hX ⊢
  exact hi _ (hx.mask hi'.1) (hi'.indicator hd) hX

theorem Mutual.mask (h : Mutual l E μ ν) (hc : ∀ᶠ i in l, Reads (E i) (C i)) :
    Mutual l E (fun i => (μ i).restrict (C i)) (fun i => (ν i).restrict (C i)) :=
  ⟨h.1.mask hc,h.2.mask hc⟩

variable [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {V : ι → Γ → ProbabilityMeasure Spin} {w : ProbabilityMeasure Γ}

theorem reassemble [∀ i, IsFiniteMeasure (μ i)] (hn : Tendsto N l atTop)
    (hq : ∀ i, Measurable (q i)) (hd : ∀ᶠ i in l, DependsOn (q i) (D i))
    (he : ∀ᶠ i in l, D i ⊆ E i) (hw : ∀ k, 0 < w.toMeasure.real {k})
    (hp : Dominates l D (fun i => mix w (V i)) μ)
    (hs : ∀ k, Mutual l E (fun i => (V i k).toMeasure)
      (fun i => (μ i).restrict {σ | q i σ = k})) :
    Mutual l E (fun i => mix w (V i)) μ := by
  have ht := TightUnder.mix (V := V) w hq
    (fun k => label_of_restriction hq hd ((hs k).2.smaller he))
  refine ⟨(ht.transfer hp hq hd).assemble hn hq
    (fun k => (mix_member V (hw k)).trans (hs k).1),?_⟩
  refine Dominates.of_limits hn fun U hu X hx hx' hz => mix_limit w hx fun k => ?_
  exact (((Dominates.restrict_right l E (fun i => {σ | q i σ = k})).trans
    (hs k).2).mono_filter hu).transfer hx hx' hz

omit [Countable Γ] in
theorem level_reads (hq : ∀ i, Measurable (q i))
    (hd : ∀ᶠ i in l, DependsOn (q i) (D i)) (k : Γ) :
    ∀ᶠ i in l, Reads (D i) {σ | q i σ = k} := by
  filter_upwards [hd] with i hi
  refine ⟨hq i (measurableSet_singleton k),fun σ τ he => ?_⟩
  simp only [Set.mem_ofPred_eq,hi he]

theorem ordinary_section [Zero Γ] (hn : Tendsto N l atTop)
    (hd : ∀ᶠ i in l, Division (A i) (B i) (E i) (G i) (J i))
    (hq : ∀ i, Measurable (q i)) (hc : ∀ᶠ i in l, DependsOn (q i) (A i ∩ B i))
    (hw : ∀ k, 0 < w.toMeasure.real {k})
    (h₀ : Mutual l E (fun _ => vacuum) (fun i => (V i 0).toMeasure))
    (hp : Dominates l (fun i => A i ∩ B i)
      (fun i => mix w (V i)) (fun i => replaced (G i) (J i)))
    (hs : ∀ k, Mutual l E (fun i => (V i k).toMeasure)
      (fun i => (both (A i) (B i) (G i) (J i)).restrict {σ | q i σ = k})) :
    Mutual l E (fun i => mix w (V i)) (fun i => replaced (G i) (J i)) ∧
      ∀ k, Mutual l E (fun i => (V i k).toMeasure)
        (fun i => (replaced (G i) (J i)).restrict {σ | q i σ = k}) := by
  have he := hd.mono fun _ hi => hi.plane
  have ht := refill_hole hd (level_reads hq hc 0) (h₀.trans (hs 0))
  have hm := reassemble hn hq hc he hw (hp.trans (ht.1.smaller he)) hs
  exact ⟨hm.trans ht.symm,fun k => (hs k).trans (ht.symm.mask
    (((level_reads hq hc k).and he).mono fun _ hi => hi.1.mono hi.2))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
