module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Endpoint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondReading

/-! Ordered scalar boundaries on arbitrary finite sets. The two extreme
boundary readings bound the single-site mean of every Gibbs law. At an
endpoint of the magnetization interval this forces the same endpoint at
every site of every cluster law, independently of the exhaustion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.StatisticalMechanics.Ising
  (siteProbe patternEquiv finiteExpectation_one abs_coordinate)
open QFTModel.ONModel3D.Ising (spinEquiv spinEquiv_apply inner_eq_mul)

variable {β : ℝ} {Λ : Finset Site} {x : Site} {ν : ProbabilityMeasure (SpinConfiguration 1)}

private theorem sign_coordinate_mono : Monotone fun b => (spinEquiv b).val 0 := by
  intro b c h
  cases b <;> cases c <;> norm_num [spinEquiv_apply]
  exact ((by decide : ¬ true ≤ false) h).elim

private theorem scalar_weight_comparison (hβ : 0 ≤ β) {σ τ : SpinConfiguration 1}
    (hστ : ∀ x, (σ x).val 0 ≤ (τ x).val 0) (η ξ : ↥Λ → Bool) :
    weight β Λ (fun x => (σ x).val) (patternEquiv Λ η) *
      weight β Λ (fun x => (τ x).val) (patternEquiv Λ ξ) ≤
    weight β Λ (fun x => (σ x).val) (patternEquiv Λ (η ⊓ ξ)) *
      weight β Λ (fun x => (τ x).val) (patternEquiv Λ (η ⊔ ξ)) := by
  have hs (x : Site) :
      let P := fun ρ a => (fillRegion Λ ρ (patternEquiv Λ a) x).val 0
      P σ (η ⊓ ξ) = min (P σ η) (P τ ξ) ∧ P τ (η ⊔ ξ) = max (P σ η) (P τ ξ) := by
    intro P
    by_cases hx : x ∈ Λ
    · simp only [P, fillRegion, dite_eq_left hx]
      exact ⟨sign_coordinate_mono.map_min, sign_coordinate_mono.map_max⟩
    · simp only [P, fillRegion, dite_eq_right hx, min_eq_left (hστ x), max_eq_right (hστ x),
        and_self]
  simp only [weight_fill, inner_eq_mul, ← Real.exp_add, Real.exp_le_exp, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hβ
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  dsimp only at hs
  rw [(hs _).1, (hs _).1, (hs _).2, (hs _).2]
  exact Sign.pair_rearrange _ _ _ _

theorem siteProbe_update_mono (hβ : 0 ≤ β) (hx : x ∈ Λ) {σ τ : SpinConfiguration 1}
    (hστ : ∀ z, (σ z).val 0 ≤ (τ z).val 0) :
    readings (updateLaw β Λ σ) (siteProbe x) ≤ readings (updateLaw β Λ τ) (siteProbe x) := by
  let F (η : Pattern 1 Λ) := (η ⟨x,hx⟩).val 0
  have he (ρ : SpinConfiguration 1) : readings (updateLaw β Λ ρ) (siteProbe x) =
      finiteExpectation β Λ (fun z => (ρ z).val) F := by
    rw [readings, integral_updateLaw, resample]
    apply congrArg (finiteExpectation β Λ (fun z => (ρ z).val))
    funext η
    change (fillRegion Λ ρ η x).val 0 = _
    rw [fillRegion, dite_eq_left hx]
  let W (ρ : SpinConfiguration 1) (η : ↥Λ → Bool) :=
    weight β Λ (fun z => (ρ z).val) (patternEquiv Λ η)
  have hw (ρ η) : 0 < W ρ η := Real.exp_pos _
  have hz (ρ) : 0 < ∑ η, W ρ η := Finset.sum_pos (fun η _ => hw ρ η) Finset.univ_nonempty
  have hm : Monotone (fun η => F (patternEquiv Λ η)) :=
    fun _ _ h => sign_coordinate_mono (h ⟨x,hx⟩)
  rw [he, he, finiteExpectation_one, finiteExpectation_one]
  exact (div_le_div_iff₀ (hz σ) (hz τ)).mpr
    (Sign.ordered_weighted_sums (hw σ) (hw τ) (scalar_weight_comparison hβ hστ) hm)

theorem scalar_siteProbe_bounds (hβ : 0 ≤ β) (hg : IsGibbsState β ν) (hx : x ∈ Λ) :
    readings (updateLaw β Λ (fun _ => spinEquiv false)) (siteProbe x) ≤
      readings ν (siteProbe x) ∧
    readings ν (siteProbe x) ≤ readings (updateLaw β Λ (fun _ => spinEquiv true)) (siteProbe x) := by
  let M (b : Bool) := readings (updateLaw β Λ (fun _ => spinEquiv b)) (siteProbe x)
  have hi := integrable_update_reading β Λ (siteProbe x) ν
  rw [gibbs_reading hg Λ]
  constructor
  · have hl := integral_mono (integrable_const (M false)) hi (fun σ =>
      siteProbe_update_mono hβ hx (σ := fun _ => spinEquiv false) (τ := σ) fun z => by
        simpa only [spinEquiv_apply, Bool.false_eq_true, ite_false] using
          (abs_le.mp (abs_coordinate (σ z)).le).1)
    simpa only [M, integral_const, probReal_univ, one_smul] using hl
  · have hu := integral_mono hi (integrable_const (M true)) (fun σ =>
      siteProbe_update_mono hβ hx (σ := σ) (τ := fun _ => spinEquiv true) fun z => by
        simpa only [spinEquiv_apply, ite_true] using (abs_le.mp (abs_coordinate (σ z)).le).2)
    simpa only [M, integral_const, probReal_univ, one_smul] using hu

theorem tendsto_updateLaw_endpoint (b : Bool) (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν)
    (hm : magnetization ν 0 =
      if b then spontaneousMagnetization 1 β else -spontaneousMagnetization 1 β)
    (Ω : ℕ → Finset Site) (hΩ : ∀ S : Finset Site, ∀ᶠ i in atTop, S ⊆ Ω i) :
    Tendsto (fun i => updateLaw β (Ω i) (fun _ => spinEquiv b)) atTop (𝓝 ν) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro μ hμ
  have hgm : IsGibbsState β μ := gibbs_of_volume_cluster
    (b := fun _ _ => (spinEquiv b).val) (σ := fun _ _ => spinEquiv b)
    tendsto_const_nhds hΩ hμ
  refine endpoint_unique hβ hgm hg (m := magnetization ν 0) ?_ ?_ (stationary_siteProbe ht)
  · cases b <;> simp [hm, abs_of_nonneg (spontaneousMagnetization_mem_Icc 1 β).1]
  intro x
  have hb := abs_le.mp (abs_reading_le_spontaneous hβ hgm x)
  have hx : ∀ᶠ i in atTop, x ∈ Ω i :=
    (hΩ {x}).mono fun _ hi => hi (Finset.mem_singleton_self _)
  have hc := continuous_readings_test (siteProbe x)
  cases b
  · have hl : readings μ (siteProbe x) ≤ readings ν (siteProbe x) :=
      (isClosed_le hc continuous_const).mem_of_mapClusterPt hμ
        (hx.mono fun _ hi => (scalar_siteProbe_bounds hβ hg hi).1)
    exact (hl.trans_eq (stationary_siteProbe ht x)).antisymm (by rw [hm]; exact hb.1)
  · have hu : readings ν (siteProbe x) ≤ readings μ (siteProbe x) :=
      (isClosed_le continuous_const hc).mem_of_mapClusterPt hμ
        (hx.mono fun _ hi => (scalar_siteProbe_bounds hβ hg hi).2)
    exact le_antisymm (by rw [hm]; exact hb.2) ((stationary_siteProbe ht x).symm.trans_le hu)

theorem tendsto_updateLaw_plus (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hm : magnetization ν 0 = spontaneousMagnetization 1 β)
    (Ω : ℕ → Finset Site) (hΩ : ∀ S : Finset Site, ∀ᶠ i in atTop, S ⊆ Ω i) :
    Tendsto (fun i => updateLaw β (Ω i) (fun _ => spinEquiv true)) atTop (𝓝 ν) :=
  tendsto_updateLaw_endpoint true hβ ht hg hm Ω hΩ

theorem tendsto_updateLaw_minus (hβ : 0 ≤ β) (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hm : magnetization ν 0 = -spontaneousMagnetization 1 β)
    (Ω : ℕ → Finset Site) (hΩ : ∀ S : Finset Site, ∀ᶠ i in atTop, S ⊆ Ω i) :
    Tendsto (fun i => updateLaw β (Ω i) (fun _ => spinEquiv false)) atTop (𝓝 ν) :=
  tendsto_updateLaw_endpoint false hβ ht hg hm Ω hΩ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
