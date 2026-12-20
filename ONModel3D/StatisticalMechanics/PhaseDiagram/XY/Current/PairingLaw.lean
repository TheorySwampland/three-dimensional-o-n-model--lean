module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Labelled
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Given the numbered directions, draw the unoriented matching at each
site independently. Conservation makes all these matchings compatible
simultaneously. The resulting probability on networks is stationary and
has the prescribed independent current marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

open ProbabilityTheory

variable {β : ℝ}

def pairingKernel : Kernel (LatticeBond → BondTape) (Site → SitePair) where
  toFun u := Measure.infinitePi fun x => (siteLaw (siteTape x u)).toMeasure
  measurable' := measurable_marks siteLaw (r := fun u x => siteTape x u) measurable_siteTape

theorem pairingKernel_apply (u : LatticeBond → BondTape) :
    pairingKernel u = Measure.infinitePi fun x => (siteLaw (siteTape x u)).toMeasure := rfl

instance : IsMarkovKernel pairingKernel where
  isProbabilityMeasure u := by rw [pairingKernel_apply]; infer_instance

theorem pairingKernel_valid (u : LatticeBond → BondTape)
    (h : ∀ x, Balanced (inbound (siteTape x u))) :
    ∀ᵐ w ∂pairingKernel u, Valid (u,w) := by
  rw [pairingKernel_apply]
  apply ae_all_iff.mpr
  intro x
  exact (measurePreserving_eval_infinitePi
    (fun y => (siteLaw (siteTape y u)).toMeasure) x).quasiMeasurePreserving.ae (siteLaw_ae (h x))

def shiftPairing (a : Site) (w : Site → SitePair) : Site → SitePair := fun x => w (a+x)

theorem measurable_shiftPairing (a : Site) : Measurable (shiftPairing a) :=
  Measurable.of_eval fun x => measurable_pi_apply (a+x)

theorem pairingKernel_shift (a : Site) (u : LatticeBond → BondTape) :
    (pairingKernel u).map (shiftPairing a) = pairingKernel (shiftTape a u) := by
  have he (x : Site) : siteTape x (shiftTape a u) = siteTape (a+x) u := siteTape_shift x a u
  simp only [pairingKernel_apply,he]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun y => (siteLaw (siteTape y u)).toMeasure) (Equiv.addLeft a).injective

def pair (ρ : ProbabilityMeasure (LatticeBond → BondTape)) : ProbabilityMeasure Network :=
  ⟨ρ.toMeasure ⊗ₘ pairingKernel,inferInstance⟩

theorem pair_fst (ρ : ProbabilityMeasure (LatticeBond → BondTape)) :
    MeasurePreserving Prod.fst (pair ρ).toMeasure ρ.toMeasure :=
  ⟨measurable_fst,Measure.fst_compProd _ _⟩

def networkLaw (hβ : 0 ≤ β) : ProbabilityMeasure Network := pair (tapeLaw hβ)

theorem networkLaw_valid (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂(networkLaw hβ).toMeasure, Valid ω :=
  Measure.ae_compProd_of_ae_ae measurableSet_valid
    ((tapeLaw_balanced hβ).mono fun u hu => pairingKernel_valid u hu)

theorem networkLaw_readPair (hβ : 0 ≤ β) :
    MeasurePreserving (fun ω : Network => readPair ω.1)
      (networkLaw hβ).toMeasure (pairLaw hβ).toMeasure :=
  (tapeLaw_readPair hβ).comp (pair_fst _)

theorem networkLaw_divergence (hβ : 0 ≤ β) :
    ∀ᵐ ω ∂(networkLaw hβ).toMeasure, ∀ x c, divergence (readCounts c ω.1) x = 0 := by
  filter_upwards [(pair_fst (tapeLaw hβ)).quasiMeasurePreserving.ae (tapeLaw_flux hβ)]
    with ω h x c
  exact (siteFlux_eq_divergence x ω.1 c).symm.trans (h x c)

theorem networkLaw_stationary (hβ : 0 ≤ β) (a : Site) :
    MeasurePreserving (shiftNetwork a) (networkLaw hβ).toMeasure (networkLaw hβ).toMeasure := by
  refine ⟨measurable_shiftNetwork a,?_⟩
  ext s hs
  change ((tapeLaw hβ).toMeasure ⊗ₘ pairingKernel).map (shiftNetwork a) s =
    ((tapeLaw hβ).toMeasure ⊗ₘ pairingKernel) s
  have hm := Kernel.measurable_kernel_prodMk_left (κ := pairingKernel) hs
  rw [Measure.map_apply (measurable_shiftNetwork a) hs,
    Measure.compProd_apply (measurable_shiftNetwork a hs),Measure.compProd_apply hs,
    ← (tapeLaw_stationary hβ a).lintegral_comp hm]
  refine lintegral_congr fun u => ?_
  rw [← pairingKernel_shift,Measure.map_apply (measurable_shiftPairing a)
    (measurable_prodMk_left hs)]
  rfl

theorem networkLaw_excess (hβ : 0 ≤ β) (x : Site) :
    Integrable (fun ω : Network => excess x (readPair ω.1)) (networkLaw hβ).toMeasure ∧
      (∫ ω, excess x (readPair ω.1) ∂(networkLaw hβ).toMeasure) =
        β * (meanBondSum (plusState β) - meanBondSum (freeState β)) := by
  have h := pairLaw_excess hβ x
  rw [← (networkLaw_readPair hβ).map_eq,integrable_map_measure
    (measurable_excess x).aestronglyMeasurable (networkLaw_readPair hβ).measurable.aemeasurable,
    integral_map (networkLaw_readPair hβ).measurable.aemeasurable
      (measurable_excess x).aestronglyMeasurable] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
