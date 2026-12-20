module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Scale
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sequences

/-! Subsequence reduction for the upper bound in continuity/quenched.md,
lines 80–95. Only indices with valid mark laws enter the compactness
argument. The limiting state obeys the unperturbed Gibbs specification. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} (P : Perturbation N)

private theorem eventually_quotient_lt_of_projections (β x b : ℝ)
    {T : ℕ → Type} [∀ i, AddCommGroup (T i)] [∀ i, Fintype (T i)]
    (π : ∀ i, Site →+ T i) (hp : ∀ S : Finset Site, ∀ᶠ i in atTop, Set.InjOn (π i) (S : Set Site))
    (h : ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ hs : ∀ i, Valid (rate (n i)) P.c,
      ∀ μ : ProbabilityMeasure (SpinConfiguration N),
        IsTranslationInvariant μ → IsGibbsState β μ →
        Tendsto (fun i => P.state β (π (n i)) (hs i) x) atTop (𝓝 μ) →
        ∀ᶠ i in atTop, P.quotient β (π (n i)) (rate (n i)) x < b) :
    ∀ᶠ n in atTop, P.quotient β (π n) (rate n) x < b := by
  by_contra hn
  obtain ⟨n,ht,hn'⟩ := exists_seq_forall_of_frequently
    ((not_eventually.mp hn).and_eventually P.eventually_valid_rate)
  have hs (i) : Valid (rate (n i)) P.c := (hn' i).2
  obtain ⟨μ,φ,hφ,hμ⟩ := CompactSpace.tendsto_subseq
    (fun i => P.state β (π (n i)) (hs i) x)
  have ht' : Tendsto (n ∘ φ) atTop atTop := ht.comp hφ.tendsto_atTop
  obtain ⟨hi,hg⟩ := P.gibbs_of_state_tendsto (x := x) (β := β) (ν := μ)
    (T := fun i => T (n (φ i))) (π := fun i => π (n (φ i))) (s := fun i => rate (n (φ i)))
    (fun i => hs (φ i)) ((tendsto_rate.comp ht').mono_right nhdsWithin_le_nhds)
    (fun S => ht'.eventually (hp S)) hμ
  obtain ⟨i,hl⟩ := (h (n ∘ φ) ht' (fun i => hs (φ i)) μ hi hg hμ).exists
  exact (hn' (φ i)).1 hl

theorem eventually_quotient_lt_of_limit (β x b : ℝ)
    (h : ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ hs : ∀ i, Valid (rate (n i)) P.c,
      ∀ μ : ProbabilityMeasure (SpinConfiguration N),
        IsTranslationInvariant μ → IsGibbsState β μ →
        Tendsto (fun i => P.state β (dyadicProjection (outer (n i))) (hs i) x) atTop (𝓝 μ) →
        ∀ᶠ i in atTop, P.quotient β (dyadicProjection (outer (n i))) (rate (n i)) x < b) :
    ∀ᶠ n in atTop, P.quotient β (dyadicProjection (outer n)) (rate n) x < b :=
  P.eventually_quotient_lt_of_projections β x b (T := fun i => DyadicTorus (outer i))
    (fun i => dyadicProjection (outer i))
    (fun S => tendsto_outer.eventually (eventually_injOn_dyadic S)) h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
