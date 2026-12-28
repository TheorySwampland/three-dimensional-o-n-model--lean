module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Cut

/-! Transfer an unlabelled mixture comparison to the cut. The
comparison can be proved on a larger angular table. A single fixed
positive weight is used to return from the mixture to a given law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical
open Chamber (branch)
open scoped Topology

variable {Γ ι : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace Γ]
  [MeasurableSingletonClass Γ] {l : Filter ι} {p : ProbabilityMeasure Γ}
  {V : ι → Γ → ProbabilityMeasure Spin} {k : Γ}
  {D H J W : ι → Set Site} {L q : ι → Spin → Γ} {N : ι → ℕ}

theorem Dominates.restrict_patch {μ ν : ι → Measure Spin}
    (h : Dominates l D μ ν) (hw : ∀ i, W i ⊆ D i) :
    Dominates l W μ ν := by
  intro ε hε
  obtain ⟨δ,hd,ht⟩ := h _ hε
  exact ⟨δ,hd,ht.mono fun i hi X hx hs => hi X hx (hs.mono (hw i))⟩

theorem Dominates.to_branch
    (h : Dominates l D (fun i => mix p (V i)) (fun i => replaced (H i) (J i)))
    (hn : Tendsto N l atTop) (hw : ∀ i, W i ⊆ D i)
    (hl : ∀ i, Measurable (L i)) (hq : ∀ i, Measurable (q i))
    (hd : ∀ i, DependsOn (q i) (D i))
    (hs : ∀ g, g ≠ k → Sector l (fun i => (V i g).toMeasure) q g)
    (hi : Increment l H J L q) :
    Dominates l W (fun i => (V i k).toMeasure) (fun i => branch (H i) (J i) (L i) k) := by
  refine Dominates.of_limits hn ?_
  intro U hU X hx hx' hz
  let Y := fun i => {τ | q i τ = k}.indicator (X i)
  have he (i) : Reads (D i) {τ | q i τ = k} :=
    ⟨hq i (measurableSet_singleton k),fun _ _ hu => by
      simp only [Set.mem_ofPred_eq,hd i hu]⟩
  have ht (i) : Valid (Y i) := (hx i).mask (he i).1
  have hy (i) : DependsOn (Y i) (D i) := (he i).indicator ((hx' i).mono (hw i))
  have h₁ := masked_mix p hq (k := k) (V := V) (fun g hg => Tendsto.mono_left (hs g hg) hU) hx hz
  have h₂ := ((h.mono_filter hU).transfer ht hy h₁).add (Tendsto.mono_left hi hU)
  rw [add_zero] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
    (fun i => integral_nonneg fun σ => ((hx i).2 σ).1)
    (fun i => branch_le _ _ (hl i) (hq i) (hx i))

variable {A : ι → Finset Site} {c : Cut l A} {P : ι → Γ → Pair} {χ : Γ}

/-- The chosen charge may be prepared away from the hole. The
unlabelled comparison is made before projecting to the smaller wall.
The pointwise comparisons with the preparation are on the wall only. -/
theorem Cut.Measures.of_mixture
    (hn : Tendsto N l atTop) (hw : ∀ i, c.W i ⊆ D i)
    (hl : ∀ i, Measurable (L i)) (hq : ∀ i, Measurable (q i))
    (hd : ∀ i, DependsOn (q i) (D i))
    (hs : ∀ g, Sector l (fun i => (V i g).toMeasure) q g)
    (hi : Increment l c.H c.J L q)
    (ha : Dominates l D (fun i => mix p (V i)) (fun i => replaced (c.H i) (c.J i)))
    (hb : Dominates l D (fun i => replaced (c.H i) (c.J i)) (fun i => mix p (V i)))
    (h₀ : 0 < p.toMeasure.real {0}) (hχ : 0 < p.toMeasure.real {χ})
    (hV : ∀ g, Dominates l c.W (fun i => (fieldMeasure (P i g)).toMeasure)
      (fun i => (V i g).toMeasure))
    (hz : Dominates l c.W (fun i => (V i 0).toMeasure) (fun _ => vacuum))
    (ht : Dominates l c.W (fun i => (V i χ).toMeasure)
      (fun i => (fieldMeasure (P i χ)).toMeasure))
    (hD : Dominates l c.D (fun _ => vacuum) (fun i => (fieldMeasure (P i χ)).toMeasure))
    (hR : Dominates l c.R (fun _ => vacuum) (fun i => (fieldMeasure (P i χ)).toMeasure)) :
    c.Measures P χ L := by
  have hu := hb.restrict_patch hw
  exact ⟨fun k => (hV k).trans (ha.to_branch hn hw hl hq hd (fun g _ => hs g) hi),
    (hu.trans (mix_member V h₀)).trans hz,(hu.trans (mix_member V hχ)).trans ht,hD,hR⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
