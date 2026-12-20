module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Pure
import ONModel3D.StatisticalMechanics.Prism.Adjacent

/-! Removing a period of two along each lattice direction, as in
ising-ii/lateral.md, line 30, and os/vector/surface.md, lines 78–88.
Each midpoint gains one translation symmetry and retains the others. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory PhaseDiagram

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

private theorem translate_midpoint (a : Site) (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    translate a (midpointLaw μ ν) = midpointLaw (translate a μ) (translate a ν) := by
  apply ext_of_observe
  intro S F
  have hc : Continuous fun σ => observe F (shift a σ) :=
    (observe F).continuous.comp (continuous_shift a)
  rw [integral_translate _ _ (observe F).continuous, midpointLaw, midpointLaw,
    integral_pairLaw _ _ _ _ _ hc, integral_pairLaw _ _ _ _ _ (observe F).continuous,
    integral_translate _ _ (observe F).continuous, integral_translate _ _ (observe F).continuous]

private theorem midpoint_swap (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    midpointLaw μ ν = midpointLaw ν μ := by
  apply ProbabilityMeasure.toMeasure_injective
  exact add_comm _ _

theorem eq_of_two_step (hg : IsGibbsState β μ)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν)
    (hp : IsPureGibbsState β ν) (h : ∀ k : Fin 3, translate (Pi.single k 2) μ = μ) :
    μ = ν := by
  suffices key : ∀ s : Finset (Fin 3), ∀ ρ : ProbabilityMeasure (SpinConfiguration N),
      IsGibbsState β ρ → (∀ k : Fin 3, translate (Pi.single k 2) ρ = ρ) →
      (∀ k : Fin 3, k ∉ s → translate (Pi.single k 1) ρ = ρ) → ρ = ν from
    key Finset.univ μ hg h (fun k hk => (hk (Finset.mem_univ k)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro ρ hρ _ ht
    exact hu ρ (Prism.translationInvariant_of_steps fun k => ht k (Finset.notMem_empty k)) hρ
  | @insert i s _ ih =>
    intro ρ hρ htwo ht
    let a : Site := Pi.single i 1
    let π := midpointLaw ρ (translate a ρ)
    have hshift (b : Site) (hb : translate b ρ = ρ) : translate b π = π := by
      unfold π
      rw [translate_midpoint, translate_add, add_comm a b, ← translate_add, hb]
    have hπ : IsGibbsState β π := pairLaw_gibbs hρ (gibbs_translate hρ a) _ _ _
    refine (endpoint_of_pure hp hρ (gibbs_translate hρ a)
      (ih π hπ (fun k => hshift _ (htwo k)) ?_)).1
    intro k hk
    by_cases hki : k = i
    · subst k
      have he : a + a = Pi.single i 2 := by rw [show a = Pi.single i 1 from rfl, ← Pi.single_add]; rfl
      change translate a π = π
      unfold π
      rw [translate_midpoint, translate_add, he, htwo, midpoint_swap]
    · exact hshift _ (ht k (by simp only [Finset.mem_insert, hki, hk, or_self, not_false_eq_true]))

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
