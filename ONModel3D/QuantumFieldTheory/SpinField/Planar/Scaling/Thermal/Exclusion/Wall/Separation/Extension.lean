module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Offset

/-! Keep an auxiliary plane when reading the charge increment.
After that reading, remove all spins that were only present on this
extension. The wall and each individual branch are unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory StatisticalMechanics
open Chamber (branch)

variable {Γ ι : Type*} [AddCommGroup Γ] {l : Filter ι} {D W G H J : ι → Set Site}
  {L a : ι → Spin → Γ} {χ : Γ}

private theorem paste_at {H G W : Set Site} (hw : G ∩ W = H)
    (z : Spin × Spin) (x : Site) (hx : x ∈ W) :
    paste G z x = paste H z x := by
  classical
  have he : x ∈ G ↔ x ∈ H := by rw [← hw]; simp [hx]
  simp [paste,keep,he]

theorem Dominates.extension (hw : ∀ i, G i ∩ W i = H i) :
    Dominates l W (fun i => replaced (H i) (J i)) (fun i => replaced (G i) (J i)) := by
  intro ε hε
  refine ⟨ε,hε,.of_forall fun i X hx hd h => ?_⟩
  unfold replaced at *
  rw [integral_map (paste_measurable _).aemeasurable hx.1.aestronglyMeasurable] at h ⊢
  exact (integral_congr_ae (.of_forall fun z => hd (paste_at (hw i) z))).trans_lt h

theorem Dominates.forget (hw : ∀ i, G i ∩ W i = H i) (hl : ∀ i, DependsOn (L i) (W i))
    (k : Γ) :
    Dominates l W (fun i => branch (G i) (J i) (L i) k)
      (fun i => branch (H i) (J i) (L i) k) := by
  intro ε hε
  refine ⟨ε,hε,.of_forall fun i X hx hd h => ?_⟩
  have he : {z | L i (paste (G i) z) - L i z.1 = k} =
      {z | L i (paste (H i) z) - L i z.1 = k} := by
    ext z
    simp only [Set.mem_ofPred_eq, hl i (paste_at (hw i) z)]
  simp only [branch] at h ⊢
  rw [he] at h
  rw [integral_map (paste_measurable _).aemeasurable hx.1.aestronglyMeasurable] at h ⊢
  exact (integral_congr_ae (.of_forall fun z => hd (paste_at (hw i) z))).symm.trans_lt h

variable [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {A : ι → Finset Site} {c : Cut l A} {P : ι → Γ → Pair} {N : ι → ℕ}
  {p : ProbabilityMeasure Γ} {V : ι → Γ → ProbabilityMeasure Spin}

/-- Extract the actual finite-wall branches from a full plane plus
wall comparison. The retained label may read outside the finite wall. -/
theorem Cut.Measures.of_offset
    (hn : Tendsto N l atTop) (hw : ∀ i, c.W i ⊆ D i) (hg : ∀ i, G i ⊆ D i)
    (he : ∀ i, G i ∩ c.W i = c.H i)
    (hl : ∀ i, Measurable (L i)) (hl' : ∀ i, DependsOn (L i) (c.B i))
    (ha : ∀ i, Measurable (a i)) (ha' : ∀ i, DependsOn (a i) (G i))
    (hs : ∀ g, Sector l (fun i => (V i g).toMeasure) (offset L a) g)
    (hm : Dominates l D (fun i => mix p (V i)) (fun i => replaced (G i) (c.J i)))
    (hr : Dominates l D (fun i => replaced (G i) (c.J i)) (fun i => mix p (V i)))
    (h₀ : 0 < p.toMeasure.real {0}) (hχ : 0 < p.toMeasure.real {χ})
    (hV : ∀ g, Dominates l c.W (fun i => (fieldMeasure (P i g)).toMeasure)
      (fun i => (V i g).toMeasure))
    (hz : Dominates l D (fun i => (V i 0).toMeasure) (fun _ => vacuum))
    (ht : Dominates l c.W (fun i => (V i χ).toMeasure)
      (fun i => (fieldMeasure (P i χ)).toMeasure))
    (hD : Dominates l c.D (fun _ => vacuum) (fun i => (fieldMeasure (P i χ)).toMeasure))
    (hR : Dominates l c.R (fun _ => vacuum) (fun i => (fieldMeasure (P i χ)).toMeasure)) :
    c.Measures P χ L := by
  have hlw (i) := (hl' i).mono (c.patch i)
  have hq := offset_measurable hl ha
  have hd := offset_on (fun i => (hlw i).mono (hw i)) (fun i => (ha' i).mono (hg i))
  have hzero : Sector l (fun _ => vacuum) (offset L a) 0 := by
    refine hz.events (.of_forall fun i => ?_) (hs 0)
    exact ⟨(hq i (measurableSet_singleton 0)).compl,fun _ _ h =>
      iff_of_eq (congrArg (· ≠ 0) (hd i h))⟩
  have hi := hzero.increment (J := c.J) hl ha ha'
  have hu := (Dominates.extension he).trans (hr.restrict_patch hw)
  refine ⟨fun k => ?_,(hu.trans (mix_member V h₀)).trans (hz.restrict_patch hw),
    (hu.trans (mix_member V hχ)).trans ht,hD,hR⟩
  exact ((hV k).trans (hm.to_branch hn hw hl hq hd (fun g _ => hs g) hi)).trans
    (Dominates.forget he hlw k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
