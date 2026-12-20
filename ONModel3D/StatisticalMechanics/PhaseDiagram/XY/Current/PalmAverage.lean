module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.AverageInverse
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PalmMove

/-! Pass from a bijection on the actual addresses of a sample to a common
past and future average at every departure site and index, simultaneously. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Palm

open Filter MeasureTheory
open scoped ENNReal Topology

variable {Ω I G : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [Countable I]
    [MeasurableSingletonClass I] {μ : Measure Ω} {A : I → Set Ω} {g : Ω × I → ℝ}
    {τ : G → Ω → Ω} {δ π : Ω × I → G × I}

/-- Bounded available readings are integrable whenever the expected root
count is finite. Their values at missing copies are immaterial. -/
theorem integrable_of_bound (hA : ∀ i, MeasurableSet (A i))
    (hfin : (∑' i, μ (A i)) < ∞) (hg : Measurable g) {C : ℝ}
    (hb : ∀ᵐ ω ∂μ, ∀ i, ω ∈ A i → |g (ω,i)| ≤ C) :
    Integrable g (measure μ A) := by
  let _ := finite hfin
  apply Integrable.of_bound hg.aestronglyMeasurable C
  rw [ae_measure_iff hA]
  simpa only [Real.norm_eq_abs] using hb

variable [AddGroup G]

/-- A predecessor on occupied addresses gives an almost sure left inverse
of the recentered successor. -/
theorem ae_leftInverse_reroot (hzero : ∀ ω, τ 0 ω = ω) (hinv : ∀ z ω, τ (-z) (τ z ω) = ω)
    (hA : ∀ i, MeasurableSet (A i))
    (hl : ∀ᵐ ω ∂μ, Set.LeftInvOn (move τ π ω) (move τ δ ω) (addresses τ A ω)) :
    ∀ᵐ x ∂measure μ A, reroot τ π (reroot τ δ x) = x := by
  rw [ae_measure_iff hA]
  filter_upwards [hl] with ω hω i hi
  have hmem : (0,i) ∈ addresses τ A ω := by simpa [addresses,hzero] using hi
  have he : (δ (ω,i)).1 + (π (reroot τ δ (ω,i))).1 = 0 ∧ (π (reroot τ δ (ω,i))).2 = i := by
    simpa [move,reroot,hzero] using hω.eq hmem
  have hdis : (π (reroot τ δ (ω,i))).1 = -(δ (ω,i)).1 :=
    add_left_cancel (he.1.trans (add_neg_cancel _).symm)
  refine Prod.ext ?_ he.2
  change τ (π (reroot τ δ (ω,i))).1 (τ (δ (ω,i)).1 ω) = ω
  rw [hdis,hinv]

/-- The rooted statement holds at once for all actual arrows of almost
every unrooted configuration. The common limit may depend on the root. -/
theorem ae_tendsto_all_roots [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hzero : ∀ ω, τ 0 ω = ω) (hinv : ∀ z ω, τ (-z) (τ z ω) = ω)
    (hA : ∀ i, MeasurableSet (A i)) (hδ : Measurable δ) (hπ : Measurable π)
    (hb : ∀ᵐ ω ∂μ, Set.BijOn (move τ δ ω) (addresses τ A ω) (addresses τ A ω))
    (hl : ∀ᵐ ω ∂μ, Set.LeftInvOn (move τ π ω) (move τ δ ω) (addresses τ A ω))
    (hfin : (∑' i, μ (A i)) < ∞) (hg : Integrable g (measure μ A)) :
    ∀ᵐ ω ∂μ, ∀ z i, τ z ω ∈ A i → ∃ r : ℝ,
      Tendsto (birkhoffAverage ℝ (reroot τ δ) g · (τ z ω,i)) atTop (𝓝 r) ∧
      Tendsto (birkhoffAverage ℝ (reroot τ π) g · (τ z ω,i)) atTop (𝓝 r) := by
  let _ := finite hfin
  have hf := measurePreserving_reroot hτ hzero hinv hA hδ hb
  have hp := measurable_reroot (fun z => (hτ z).measurable) hπ
  have hi := ae_leftInverse_reroot hzero hinv hA hl
  have hav := ae_tendsto_birkhoffAverage_of_ae_leftInverse hf hp hi hg
  refine ae_all_roots hτ hA (P := fun x => ∃ r : ℝ,
    Tendsto (birkhoffAverage ℝ (reroot τ δ) g · x) atTop (𝓝 r) ∧
    Tendsto (birkhoffAverage ℝ (reroot τ π) g · x) atTop (𝓝 r)) ?_
  exact hav.mono fun _ h => ⟨_,h⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Palm
end
