module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.TorusDLR
import Mathlib.Topology.Ultrafilter

/-! Periodic approximations with arbitrary finite quotients whose fixed
windows are eventually embedded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ι : Type*} {l : Filter ι} {t : ι → ℝ}
  {T : ι → Type} [∀ i, AddCommGroup (T i)] [∀ i, Fintype (T i)]
  {p : ∀ i, Site →+ T i}

def torusState (N : ℕ+) (β : ℝ) {A : Type} [AddCommGroup A] [Fintype A] (q : Site →+ A) :
    ProbabilityMeasure (SpinConfiguration N) :=
  periodLaw q (torusLaw N β q)

theorem stationary_torusState (N : ℕ+) (β : ℝ) {A : Type} [AddCommGroup A] [Fintype A]
    (q : Site →+ A) : IsTranslationInvariant (torusState N β q) :=
  stationary_periodLaw q (stationary_torusLaw N β q)

theorem gibbs_of_torus_tendsto [l.NeBot] (ht : Tendsto t l (𝓝 β))
    (hp : ∀ S : Finset Site, ∀ᶠ i in l, Set.InjOn (p i) (S : Set Site))
    (hu : Tendsto (fun i => torusState N (t i) (p i)) l (𝓝 ν)) :
    IsTranslationInvariant ν ∧ IsGibbsState β ν := by
  refine ⟨(isClosed_translationInvariant N).mem_of_tendsto hu
    (Eventually.of_forall fun i => stationary_torusState _ _ _),?_⟩
  apply gibbs_of_eventually_resample ht hu
  intro Λ S F
  filter_upwards [hp (neighborhood Λ ∪ S)] with i hi
  exact integral_resample_torus _ hi F

theorem gibbs_of_torus_cluster (ht : Tendsto t l (𝓝 β))
    (hp : ∀ S : Finset Site, ∀ᶠ i in l, Set.InjOn (p i) (S : Set Site))
    (hu : MapClusterPt ν l (fun i => torusState N (t i) (p i))) :
    IsTranslationInvariant ν ∧ IsGibbsState β ν := by
  obtain ⟨U,hU,hu'⟩ := mapClusterPt_iff_ultrafilter.mp hu
  exact gibbs_of_torus_tendsto (ht.mono_left hU) (fun S => (hp S).filter_mono hU) hu'

theorem tendsto_torus_of_stationary_unique
    (h : ∀ μ, IsTranslationInvariant μ → IsGibbsState β μ → μ = ν)
    (ht : Tendsto t l (𝓝 β))
    (hp : ∀ S : Finset Site, ∀ᶠ i in l, Set.InjOn (p i) (S : Set Site)) :
    Tendsto (fun i => torusState N (t i) (p i)) l (𝓝 ν) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro μ hμ
  exact (gibbs_of_torus_cluster ht hp hμ).elim (h μ)

/-- A macroscopic squared spin average in periodic volumes implies a lower
bound for the bulk order parameter at the limiting temperature. -/
theorem sq_spontaneousMagnetization_ge_of_torus [l.NeBot] (ht : Tendsto t l (𝓝 β))
    (hp : ∀ S : Finset Site, ∀ᶠ i in l, Set.InjOn (p i) (S : Set Site))
    {c : ℝ} (hb : ∀ᶠ i in l, c ≤
      ∫ η, ‖torusMean η‖ ^ 2 ∂(torusLaw N (t i) (p i)).toMeasure) :
    c ≤ spontaneousMagnetization N β ^ 2 := by
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le l
  let u := fun i => torusState N (t i) (p i)
  have hu : Tendsto u U (𝓝 (U.map u).lim) := (U.map u).le_nhds_lim
  obtain ⟨hν,gν⟩ := gibbs_of_torus_tendsto (ht.mono_left hU)
    (fun S => (hp S).filter_mono hU) hu
  apply sq_spontaneousMagnetization_ge_of_tendsto hu hν gν
  intro F hf
  exact (hb.filter_mono hU).mono fun i hi =>
    hi.trans (integral_torusMean_le_test (p i) (stationary_torusLaw _ _ _) hf)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
