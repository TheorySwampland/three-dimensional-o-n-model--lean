module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Split

/-! A long-range pair of observations suffices to screen a selected cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory

namespace Cluster

variable {Ω E H : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace H]
    {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Compare one coordinate to all other coordinates using any pair of
measurable endpoints through which these two groups factor. -/
theorem distance_le {X : Ω → Data n} {k : Fin n}
    {a : Ω → E} {b : Ω → H} (ha : Measurable a) (hb : Measurable b)
    (hf : ∃ f : E → Record, Measurable f ∧ ∀ ω, f (a ω) = X ω k)
    (hg : ∀ l ≠ k, ∃ g : H → Record, Measurable g ∧ ∀ ω, g (b ω) = X ω l) :
    distance (P.map X) k ≤
      tvDist (P.map (fun ω => (a ω, b ω))) ((P.map a).prod (P.map b)) := by
  obtain ⟨f, hfm, hfe⟩ := hf
  have ho (l) : ∃ g : H → Record, Measurable g ∧ (l ≠ k → ∀ ω, g (b ω) = X ω l) := by
    by_cases h : l = k
    · exact ⟨fun _ => 0, measurable_const, fun h' => (h' h).elim⟩
    obtain ⟨g, hm, he⟩ := hg l h
    exact ⟨g, hm, fun _ => he⟩
  choose g hgm hge using ho
  let Φ (z : E × H) (l : Fin n) := if l = k then f z.1 else g l z.2
  have hΦ : Measurable Φ := by
    refine Measurable.of_eval fun l => ?_
    by_cases h : l = k
    · simp only [Φ, ite_eq_left h]
      exact hfm.comp measurable_fst
    · simp only [Φ, ite_eq_right h]
      exact (hgm l).comp measurable_snd
  have he : Φ ∘ (fun ω => (a ω,b ω)) = X := by
    funext ω l
    by_cases h : l = k
    · subst l
      simp only [Function.comp_apply, Φ, ite_true, hfe]
    · simp only [Function.comp_apply, Φ, ite_eq_right h, hge _ h]
  have ht : Φ ∘ Prod.map a b = splice k ∘ Prod.map X X := by
    funext z l
    change (if l = k then f (a z.1) else g l (b z.2)) =
      (if l = k then X z.1 l else X z.2 l)
    by_cases h : l = k
    · subst l
      simp only [ite_true, hfe]
    · simp only [ite_eq_right h, hge _ h]
  have hx : Measurable X := he ▸ hΦ.comp (ha.prodMk hb)
  have hp : IsProbabilityMeasure (P.map (fun ω => (a ω,b ω))) :=
    (Measure.isProbabilityMeasure_map_iff (ha.prodMk hb).aemeasurable).mpr inferInstance
  have hpa := (Measure.isProbabilityMeasure_map_iff (μ := P) ha.aemeasurable).mpr inferInstance
  have hpb := (Measure.isProbabilityMeasure_map_iff (μ := P) hb.aemeasurable).mpr inferInstance
  have hu := tvDist_map_le (P.map (fun ω => (a ω,b ω))) ((P.map a).prod (P.map b)) hΦ
  rw [Measure.map_map hΦ (ha.prodMk hb), he, Measure.map_prod_map _ _ ha hb,
    Measure.map_map hΦ (ha.prodMap hb), ht, ← Measure.map_map (measurable_splice k)
      (hx.prodMap hx), ← Measure.map_prod_map _ _ hx hx] at hu
  rw [Measure.map_prod_map _ _ ha hb]
  exact hu

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
