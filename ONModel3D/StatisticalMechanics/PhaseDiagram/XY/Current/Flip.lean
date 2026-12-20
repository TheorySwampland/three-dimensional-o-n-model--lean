module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Coin
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LabelStepFlip
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.PairingLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SpliceLocal

/-! Reverse the first direction independently on each infinite orbit.
A translation can change the selected representatives. Reindexing the
fair bits for each fixed network shows that the flipped law is stationary.
No equality between the original and flipped laws is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

variable {β : ℝ}

theorem measurableSet_admissible : MeasurableSet {ω : Network | Admissible ω} := by
  change MeasurableSet ({ω : Network | Valid ω} ∩
    {ω : Network | ∀ x c, siteFlux (siteTape x ω.1) c = 0})
  apply measurableSet_valid.inter
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun c => ?_
  have hm : Measurable fun ω : Network => siteTape x ω.1 :=
    (measurable_siteTape x).comp measurable_fst
  exact hm (Set.to_countable {s : SiteTape | siteFlux s c = 0}).measurableSet

theorem networkLaw_admissible (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂(networkLaw hβ).toMeasure, Admissible ω :=
  (networkLaw_valid hβ).and ((pair_fst (tapeLaw hβ)).quasiMeasurePreserving.ae (tapeLaw_flux hβ))

theorem flipNetwork_edgeFlux (ω : Network) (coins : Address → Bool) (e : LatticeBond) :
    edgeFlux ((flipNetwork ω coins).1 e) .red - edgeFlux ((flipNetwork ω coins).1 e) .blue =
      edgeFlux (ω.1 e) .red - edgeFlux (ω.1 e) .blue := by
  have h (u : BondTape) :
      edgeFlux u .red - edgeFlux u .blue = ∑ j, sign (u.2 j).2 := (sum_D u.2).symm
  rw [h,h]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg sign (flipNetwork_second ω coins e j)

theorem flipNetwork_siteFlux (ω : Network) (coins : Address → Bool) (x : Site) :
    siteFlux (siteTape x (flipNetwork ω coins).1) .red -
        siteFlux (siteTape x (flipNetwork ω coins).1) .blue =
      siteFlux (siteTape x ω.1) .red - siteFlux (siteTape x ω.1) .blue := by
  unfold siteFlux siteTape
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_sub_sub_comm,flipNetwork_edgeFlux,flipNetwork_edgeFlux,sub_sub_sub_comm]

theorem siteFlux_flipNetwork {ω : Network} (hω : Valid ω) (coins : Address → Bool) (x : Site)
    (hs : ∀ c, siteFlux (siteTape x ω.1) c = 0) (c : Colour) :
    siteFlux (siteTape x (flipNetwork ω coins).1) c = 0 := by
  have hv := valid_flipNetwork hω coins
  have hd := flipNetwork_siteFlux ω coins x
  rw [hs .red,hs .blue] at hd
  have ha := (balanced_iff_sum_zero _).mp (hv x).balanced
  rw [sum_inbound] at ha
  cases c <;> omega

theorem Admissible.flip {ω : Network} (h : Admissible ω) (coins : Address → Bool) :
    Admissible (flipNetwork ω coins) :=
  ⟨valid_flipNetwork h.1 coins,fun x => siteFlux_flipNetwork h.1 coins x (h.2 x)⟩

def flippedLaw (hβ : 0 ≤ β) : ProbabilityMeasure Network :=
  ((networkLaw hβ).prod (⟨coinLaw,inferInstance⟩ : ProbabilityMeasure (Address → Bool))).map
    (fun p => flipNetwork p.1 p.2)

theorem flippedLaw_eq (hβ : 0 ≤ β) :
    (flippedLaw hβ).toMeasure =
      ((networkLaw hβ).toMeasure.prod coinLaw).map (fun p => flipNetwork p.1 p.2) := rfl

theorem flippedLaw_admissible (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂(flippedLaw hβ).toMeasure, Admissible ω := by
  rw [flippedLaw_eq,ae_map_iff measurable_flipNetwork.aemeasurable measurableSet_admissible]
  have hm : MeasurePreserving Prod.fst ((networkLaw hβ).toMeasure.prod coinLaw)
      (networkLaw hβ).toMeasure := measurePreserving_fst
  exact (hm.quasiMeasurePreserving.ae (networkLaw_admissible hβ)).mono fun p h => h.flip p.2

theorem flippedLaw_valid (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂(flippedLaw hβ).toMeasure, Valid ω :=
  (flippedLaw_admissible hβ).mono fun _ h => h.1

theorem flippedLaw_stationary (hβ : 0 ≤ β) (a : Site) :
    MeasurePreserving (shiftNetwork a) (flippedLaw hβ).toMeasure (flippedLaw hβ).toMeasure := by
  refine ⟨measurable_shiftNetwork a,?_⟩
  ext s hs
  rw [flippedLaw_eq,Measure.map_apply (measurable_shiftNetwork a) hs,
    Measure.map_apply measurable_flipNetwork (measurable_shiftNetwork a hs),
    Measure.map_apply measurable_flipNetwork hs,
    Measure.prod_apply (measurable_flipNetwork (measurable_shiftNetwork a hs)),
    Measure.prod_apply (measurable_flipNetwork hs),
    ← (networkLaw_stationary hβ a).lintegral_comp
      (measurable_measure_prodMk_left (measurable_flipNetwork hs))]
  refine lintegral_congr fun ω => ?_
  have he := (coinLaw_preserving (coinPerm a ω)).measure_preimage
    (measurable_prodMk_left (x := shiftNetwork a ω) (measurable_flipNetwork hs)).nullMeasurableSet
  refine Eq.trans (congrArg coinLaw ?_) he
  ext coins
  simp only [Set.mem_preimage,flipNetwork_shift]

theorem flippedLaw_lengths (hβ : 0 ≤ β) :
    (flippedLaw hβ).toMeasure.map (fun ω e => (ω.1 e).1) =
      (networkLaw hβ).toMeasure.map (fun ω e => (ω.1 e).1) := by
  have hm : Measurable (fun ω : Network => fun e => (ω.1 e).1) :=
    Measurable.of_eval fun e => (measurable_of_countable (fun u : BondTape => u.1)).comp
      ((measurable_pi_apply e).comp measurable_fst)
  rw [flippedLaw_eq,Measure.map_map hm measurable_flipNetwork]
  change ((networkLaw hβ).toMeasure.prod coinLaw).map
    ((fun ω : Network => fun e => (ω.1 e).1) ∘ Prod.fst) = _
  rw [← Measure.map_map hm measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
