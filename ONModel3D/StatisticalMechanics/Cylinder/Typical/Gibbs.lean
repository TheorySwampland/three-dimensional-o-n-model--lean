module

public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Resample
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ContinuousDiagram
import Mathlib.Tactic

/-! Infinite-volume consequences of a subextensive tilt. The ordered length separates the limiting local and global moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

open PhaseDiagram Filter
open PhaseDiagram.Periodic (blockMoment continuous_blockMoment blockMoment_lower_of_length)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {T : ι → Type}
  [∀ i, AddCommGroup (T i)] [∀ i, Fintype (T i)]
  {N : ℕ+} {β ε : ℝ} {s : ι → ℝ} {p : ∀ i, Site →+ T i}

theorem gibbs [l.NeBot] {ν : ProbabilityMeasure (SpinConfiguration N)}
    (hs : Tendsto (fun i => |s i| / Fintype.card (T i)) l (𝓝 0))
    (hp : ∀ S : Finset Site, ∀ᶠ i in l, Set.InjOn (p i) (S : Set Site))
    (hu : Tendsto (fun i => state N β (p i) (s i)) l (𝓝 ν)) :
    IsTranslationInvariant ν ∧ IsGibbsState β ν := by
  refine ⟨(isClosed_translationInvariant N).mem_of_tendsto hu
    (.of_forall fun _ => invariant _ _ _ _), ?_⟩
  rw [isGibbsState_iff]
  intro Λ S F
  let G := centered β Λ F
  have hj := ((ProbabilityMeasure.continuous_integral_continuousMap G).tendsto _).comp hu
  have hz : Tendsto (fun i => ∫ σ, G σ ∂(state N β (p i) (s i)).toMeasure) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((hp (neighborhood Λ ∪ S)).mono fun i hi => resample_bound β (s i) hi F) ?_
    simpa only [zero_mul, Real.exp_zero, sub_self, mul_zero] using
      (((hs.mul_const ((2 : ℝ) * Λ.card)).rexp.sub_const 1).const_mul ‖G‖)
  have he : (∫ σ, G σ ∂ν.toMeasure) = 0 := tendsto_nhds_unique hj hz
  dsimp only [G, centered, ContinuousMap.coe_mk] at he
  rw [integral_sub ((observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_resample β Λ (observe F)).integrable_of_hasCompactSupport (.of_compactSpace _))]
    at he
  exact sub_eq_zero.mp he

theorem refine_not {P : ι → Prop} (h : ¬ ∀ᶠ i in l, P i) :
    ∃ U : Ultrafilter ι, (U : Filter ι) ≤ l ∧ ∀ᶠ i in U, ¬ P i := by
  have := frequently_iff_neBot.mp (not_eventually.mp h)
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (l ⊓ 𝓟 {i | ¬ P i})
  exact ⟨U, hU.trans inf_le_left, le_principal_iff.mp (hU.trans inf_le_right)⟩

theorem upper (N : ℕ+) (β : ℝ)
    (hs : Tendsto (fun i => |s i| / Fintype.card (T i)) l (𝓝 0))
    (hp : ∀ S : Finset Site, ∀ᶠ i in l, Set.InjOn (p i) (S : Set Site))
    (he : 0 < ε) :
    ∀ᶠ i in l, moment N β (p i) (s i) < spontaneousMagnetization N β ^ 2 + ε := by
  by_contra h
  obtain ⟨U,hU,hc⟩ := refine_not h
  let u := fun i => state N β (p i) (s i)
  have hu : Tendsto u U (𝓝 (U.map u).lim) := (U.map u).le_nhds_lim
  obtain ⟨ht,hg⟩ := gibbs (hs.mono_left hU) (fun S => (hp S).filter_mono hU) hu
  apply (lt_add_of_pos_right (spontaneousMagnetization N β ^ 2) he).not_ge
  apply sq_spontaneousMagnetization_ge_of_tendsto hu ht hg
  intro F hF
  exact hc.mono fun i hi => (le_of_not_gt hi).trans
    (integral_torusMean_le_test (p i) (stationary N β (p i) (s i)) hF)

theorem lower (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hs : Tendsto (fun i => |s i| / Fintype.card (T i)) l (𝓝 0))
    (hp : ∀ S : Finset Site, ∀ᶠ i in l, Set.InjOn (p i) (S : Set Site))
    (he : 0 < ε) (B : Finset Site) (hB : B.Nonempty) :
    ∀ᶠ i in l, spontaneousMagnetization N β ^ 2 - ε < blockMoment B (state N β (p i) (s i)) := by
  by_contra h
  obtain ⟨U,hU,hc⟩ := refine_not h
  let u := fun i => state N β (p i) (s i)
  have hu : Tendsto u U (𝓝 (U.map u).lim) := (U.map u).le_nhds_lim
  obtain ⟨ht,hg⟩ := gibbs (hs.mono_left hU) (fun S => (hp S).filter_mono hU) hu
  have h1 := blockMoment_lower_of_length (fun _ => ergodic_length_of_two_le hN hβ) ht hg B hB
  have h2 := le_of_tendsto (((continuous_blockMoment N B).tendsto _).comp hu)
    (hc.mono fun _ hi => le_of_not_gt hi)
  linarith


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end
