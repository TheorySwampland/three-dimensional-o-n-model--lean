module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PairingLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceDecorated
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Local convergence of the paired networks. A window reads numbered
bonds and the pairings at a subset of its sites. Integrating over the
pairings first gives a bounded function of the incident bonds alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

open ProbabilityTheory

variable {β : ℝ} {Λ T : Finset Site}

/-- Pack the tapes of all bonds meeting the box and the retained pairings. -/
def cut (Λ T : Finset Site) (ω : Network) : Decorated Λ T :=
  ((incidentBonds Λ).restrict ω.1,T.restrict ω.2)

theorem measurable_cut (Λ T : Finset Site) : Measurable (cut Λ T) :=
  ((incidentBonds Λ).measurable_restrict.comp measurable_fst).prodMk
    (T.measurable_restrict.comp measurable_snd)

theorem pairingKernel_cut (h : T ⊆ Λ) (u : LatticeBond → BondTape) :
    (pairingKernel u).map (T.restrict (π := fun _ => SitePair)) =
      boxPairingKernel h ((incidentBonds Λ).restrict u) := by
  rw [pairingKernel_apply,Measure.infinitePi_map_restrict,boxPairingKernel_apply]
  rfl

theorem pair_cut (ρ : ProbabilityMeasure (LatticeBond → BondTape)) (h : T ⊆ Λ) :
    (pair ρ).toMeasure.map (cut Λ T) =
      ρ.toMeasure.map ((incidentBonds Λ).restrict (π := fun _ => BondTape)) ⊗ₘ
        boxPairingKernel h := by
  ext s hs
  change (ρ.toMeasure ⊗ₘ pairingKernel).map (cut Λ T) s = _
  rw [Measure.map_apply (measurable_cut Λ T) hs,
    Measure.compProd_apply (measurable_cut Λ T hs),Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (incidentBonds Λ).measurable_restrict]
  apply lintegral_congr
  intro u
  rw [← pairingKernel_cut,Measure.map_apply T.measurable_restrict (measurable_prodMk_left hs)]
  rfl

def networkVolume (hβ : 0 ≤ β) (Λ : Finset Site) : ProbabilityMeasure Network :=
  pair (tapeVolume hβ Λ)

theorem tapeVolume_box (hβ : 0 ≤ β) (Λ : Finset Site) :
    (tapeVolume hβ Λ).toMeasure.map ((incidentBonds Λ).restrict (π := fun _ => BondTape)) =
      (numberedLaw hβ Λ).toMeasure := by
  let j : ↥(incidentBonds Λ) ↪ LatticeBond := Function.Embedding.subtype _
  have hj (i : ↥(incidentBonds Λ)) : j i ∈ incidentBonds Λ := i.property
  have he := tapeVolume_marginal hβ j hj
  have hid : (fun u : BoxTape Λ => u ∘ liftBond j hj) = id := rfl
  rw [hid,Measure.map_id] at he
  exact he

theorem networkVolume_cut (hβ : 0 ≤ β) (h : T ⊆ Λ) :
    (networkVolume hβ Λ).toMeasure.map (cut Λ T) = (decoratedLaw hβ Λ T h).toMeasure := by
  rw [networkVolume,pair_cut _ h,tapeVolume_box]
  rfl

theorem networkVolume_event (hβ : 0 ≤ β) (h : T ⊆ Λ) (s : Set (Decorated Λ T)) :
    (networkVolume hβ Λ).toMeasure.real (cut Λ T ⁻¹' s) =
      (decoratedLaw hβ Λ T h).toMeasure.real s := by
  rw [measureReal_def,measureReal_def,← networkVolume_cut,
    Measure.map_apply (measurable_cut Λ T) (Set.to_countable s).measurableSet]

private theorem integral_cut (ρ : ProbabilityMeasure (LatticeBond → BondTape)) (h : T ⊆ Λ)
    {F : Decorated Λ T → ℝ} {C : ℝ} (hF : ∀ v, ‖F v‖ ≤ C) :
    (∫ ω, F (cut Λ T ω) ∂(pair ρ).toMeasure) =
      ∫ u, (∫ w, F ((incidentBonds Λ).restrict u,w)
        ∂boxPairingKernel h ((incidentBonds Λ).restrict u)) ∂ρ.toMeasure := by
  have hm := (measurable_of_countable F).aestronglyMeasurable
    (μ := (pair ρ).toMeasure.map (cut Λ T))
  have hi : Integrable F ((pair ρ).toMeasure.map (cut Λ T)) :=
    Integrable.of_bound hm C (Eventually.of_forall hF)
  rw [← integral_map (measurable_cut Λ T).aemeasurable hm]
  rw [pair_cut ρ h] at hi ⊢
  rw [Measure.integral_compProd hi]
  exact integral_map (incidentBonds Λ).measurable_restrict.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable

variable {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}

theorem tendsto_network_integral (hβ : 0 ≤ β) (h : T ⊆ Λ)
    {F : Decorated Λ T → ℝ} {C : ℝ} (hF : ∀ v, ‖F v‖ ≤ C)
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => ∫ ω, F (cut Λ T ω) ∂(networkVolume hβ (Ω i)).toMeasure) l
      (𝓝 (∫ ω, F (cut Λ T ω) ∂(networkLaw hβ).toMeasure)) := by
  let G := fun u : BoxTape Λ => ∫ w, F (u,w) ∂boxPairingKernel h u
  have hg (u) : ‖G u‖ ≤ C :=
    (norm_integral_le_of_norm_le_const (μ := boxPairingKernel h u) (f := fun w => F (u,w))
      (Eventually.of_forall fun w => hF (u,w))).trans_eq (by rw [probReal_univ,mul_one])
  simp only [networkVolume,networkLaw,integral_cut _ h hF]
  exact tendsto_tapeLaw_integral hβ (Function.Embedding.subtype
    (fun e => e ∈ incidentBonds Λ)) hg hΩ

theorem tendsto_network_cut (hβ : 0 ≤ β) (h : T ⊆ Λ) (s : Set (Decorated Λ T))
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => (networkVolume hβ (Ω i)).toMeasure.real (cut Λ T ⁻¹' s)) l
      (𝓝 ((networkLaw hβ).toMeasure.real (cut Λ T ⁻¹' s))) := by
  have hs (v) : ‖s.indicator (1 : Decorated Λ T → ℝ) v‖ ≤ 1 := by
    by_cases hv : v ∈ s <;> simp [hv]
  have he (ω : Network) : s.indicator (1 : Decorated Λ T → ℝ) (cut Λ T ω) =
      (cut Λ T ⁻¹' s).indicator (1 : Network → ℝ) ω := by
    by_cases hw : cut Λ T ω ∈ s <;> simp [hw]
  simpa only [he,integral_indicator_one (measurable_cut Λ T (Set.to_countable s).measurableSet)]
    using tendsto_network_integral hβ h hs hΩ

theorem tendsto_network_event (hβ : 0 ≤ β) (S : Finset LatticeBond) (T : Finset Site)
    (s : Set Network) (hs : ∀ ω ω' : Network, (∀ e ∈ S, ω.1 e = ω'.1 e) →
      (∀ x ∈ T, ω.2 x = ω'.2 x) → (ω ∈ s ↔ ω' ∈ s))
    (hΩ : ∀ U : Finset Site, ∀ᶠ i in l, U ⊆ Ω i) :
    Tendsto (fun i => (networkVolume hβ (Ω i)).toMeasure.real s) l
      (𝓝 ((networkLaw hβ).toMeasure.real s)) := by
  let Λ := T ∪ S.image Prod.fst
  have hT : T ⊆ Λ := Finset.subset_union_left
  have hS : S ⊆ incidentBonds Λ := fun e he =>
    mem_incident.mpr (.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)))
  have he : cut Λ T ⁻¹' (cut Λ T '' s) = s := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro ω' ⟨ω,hω,h⟩
    exact (hs ω ω' (fun e he => congrFun (congrArg Prod.fst h) ⟨e,hS he⟩)
      (fun x hx => congrFun (congrArg Prod.snd h) ⟨x,hx⟩)).mp hω
  simpa only [he] using tendsto_network_cut hβ hT (cut Λ T '' s) hΩ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
