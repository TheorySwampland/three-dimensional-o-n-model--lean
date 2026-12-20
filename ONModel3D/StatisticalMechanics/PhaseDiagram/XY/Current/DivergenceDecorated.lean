module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceSwitch
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Draw independent pairings at a retained subset of sites. The same
probability kernel can be used in sectors with sources at the omitted
sites. A switch along matched copies preserves every retained pairing
factor as well as the numbered weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

variable {Λ T : Finset Site} {β : ℝ}

abbrev Decorated (Λ T : Finset Site) := BoxTape Λ × (↥T → SitePair)

def BoxFits (h : T ⊆ Λ) (u : BoxTape Λ) (w : ↥T → SitePair) : Prop :=
  ∀ x : ↥T, Fits (boxSiteTape ⟨x.val,h x.property⟩ u) (w x)

def ClosedOn (h : T ⊆ Λ) (M : BoxMask Λ) (w : ↥T → SitePair) : Prop :=
  ∀ x : ↥T, ∀ j, siteMask M ⟨x.val,h x.property⟩ ((w x).2.val j) =
    siteMask M ⟨x.val,h x.property⟩ j

def boxPairingKernel (h : T ⊆ Λ) : Kernel (BoxTape Λ) (↥T → SitePair) where
  toFun u := Measure.pi fun x : ↥T => (siteLaw (boxSiteTape ⟨x.val,h x.property⟩ u)).toMeasure
  measurable' := measurable_of_countable _

theorem boxPairingKernel_apply (h : T ⊆ Λ) (u : BoxTape Λ) :
    boxPairingKernel h u =
      Measure.pi fun x : ↥T => (siteLaw (boxSiteTape ⟨x.val,h x.property⟩ u)).toMeasure := rfl

instance (h : T ⊆ Λ) : IsMarkovKernel (boxPairingKernel h) where
  isProbabilityMeasure u := by
    rw [boxPairingKernel_apply]
    infer_instance

theorem boxPairingKernel_mass (h : T ⊆ Λ) (u : BoxTape Λ) (w : ↥T → SitePair) :
    (boxPairingKernel h u).real {w} =
      ∏ x : ↥T, (siteLaw (boxSiteTape ⟨x.val,h x.property⟩ u)).toMeasure.real {w x} := by
  rw [measureReal_def,boxPairingKernel_apply,Measure.pi_singleton,ENNReal.toReal_prod]
  rfl

theorem boxPairingKernel_fits (h : T ⊆ Λ) (u : BoxTape Λ)
    (hu : ∀ x : ↥T, Balanced (inbound (boxSiteTape ⟨x.val,h x.property⟩ u))) :
    ∀ᵐ w ∂boxPairingKernel h u, BoxFits h u w := by
  rw [boxPairingKernel_apply]
  apply ae_all_iff.mpr
  intro x
  have he := measurePreserving_eval
    (fun y : ↥T => (siteLaw (boxSiteTape ⟨y.val,h y.property⟩ u)).toMeasure) x
  exact he.quasiMeasurePreserving.ae (siteLaw_ae (hu x))

def decoratedMass (β : ℝ) (Λ T : Finset Site) (h : T ⊆ Λ) (d g : ↥Λ → ℤ)
    (p : Decorated Λ T) : ℝ :=
  numberedMass β Λ d g p.1 * (boxPairingKernel h p.1).real {p.2}

theorem decoratedMass_nonneg (hβ : 0 ≤ β) (h : T ⊆ Λ) (d g : ↥Λ → ℤ)
    (p : Decorated Λ T) : 0 ≤ decoratedMass β Λ T h d g p :=
  mul_nonneg (numberedMass_nonneg hβ d g p.1) measureReal_nonneg

theorem hasSum_real_atom {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] (μ : Measure X) [IsProbabilityMeasure μ] :
    HasSum (fun x => μ.real {x}) 1 := by
  have he : ∑' x, μ {x} = 1 := by
    simpa only [Set.indicator_univ,measure_univ] using
      μ.tsum_indicator_apply_singleton Set.univ MeasurableSet.univ
  have hs := ENNReal.hasSum_toReal (f := fun x => μ {x}) (he ▸ ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun x => measure_ne_top μ {x}),he,ENNReal.toReal_one] at hs
  exact hs

theorem hasSum_decoratedMass (hβ : 0 ≤ β) (h : T ⊆ Λ) {d g : ↥Λ → ℤ} {s : ℝ}
    (hs : HasSum (numberedMass β Λ d g) s) : HasSum (decoratedMass β Λ T h d g) s := by
  have hw (u : BoxTape Λ) : HasSum (fun w => decoratedMass β Λ T h d g (u,w))
      (numberedMass β Λ d g u) := by
    simpa only [decoratedMass,mul_one] using
      (hasSum_real_atom (boxPairingKernel h u)).mul_left (numberedMass β Λ d g u)
  have ht : Summable (decoratedMass β Λ T h d g) :=
    (summable_prod_of_nonneg (decoratedMass_nonneg hβ h d g)).mpr
      ⟨fun u => (hw u).summable,hs.summable.congr fun u => (hw u).tsum_eq.symm⟩
  exact ht.hasSum_iff.mpr ((ht.hasSum.prod_fiberwise hw).unique hs)

theorem hasSum_decoratedMass_dipole (hβ : 0 ≤ β) (h : T ⊆ Λ) (x y : ↥Λ) :
    HasSum (decoratedMass β Λ T h (dipole x y) (dipole x y))
      ((∫ σ, ⟪(σ x.val).val,(σ y.val).val⟫_ℝ ∂(plusLaw β Λ).toMeasure) *
       (∫ σ, ⟪(σ x.val).val,(σ y.val).val⟫_ℝ ∂(freeLaw β Λ).toMeasure)) :=
  hasSum_decoratedMass hβ h (hasSum_numberedMass_dipole hβ x y)

def decoratedLaw (hβ : 0 ≤ β) (Λ T : Finset Site) (h : T ⊆ Λ) :
    ProbabilityMeasure (Decorated Λ T) :=
  ⟨(numberedLaw hβ Λ).toMeasure ⊗ₘ boxPairingKernel h,inferInstance⟩

theorem decoratedLaw_fst (hβ : 0 ≤ β) (h : T ⊆ Λ) :
    MeasurePreserving Prod.fst (decoratedLaw hβ Λ T h).toMeasure (numberedLaw hβ Λ).toMeasure :=
  ⟨measurable_fst,Measure.fst_compProd _ _⟩

theorem decoratedLaw_singleton (hβ : 0 ≤ β) (h : T ⊆ Λ) (p : Decorated Λ T) :
    (decoratedLaw hβ Λ T h).toMeasure.real {p} = decoratedMass β Λ T h 0 0 p := by
  rcases p with ⟨u,w⟩
  change ((numberedLaw hβ Λ).toMeasure ⊗ₘ boxPairingKernel h).real {(u,w)} =
    numberedMass β Λ 0 0 u * (boxPairingKernel h u).real {w}
  rw [← numberedLaw_singleton hβ,measureReal_def,← Set.singleton_prod_singleton,
    Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    lintegral_singleton,ENNReal.toReal_mul]
  exact mul_comm _ _

theorem decoratedLaw_support (hβ : 0 ≤ β) (h : T ⊆ Λ) :
    ∀ᵐ p ∂(decoratedLaw hβ Λ T h).toMeasure, HasFlux p.1 0 0 ∧ BoxFits h p.1 p.2 := by
  apply Measure.ae_compProd_of_ae_ae MeasurableSet.of_discrete
  filter_upwards [numberedLaw_hasFlux hβ Λ] with u hu
  exact (boxPairingKernel_fits h u (fun _ => hu.balanced _ rfl)).mono fun _ hw => ⟨hu,hw⟩

theorem decoratedMass_switchBox (β : ℝ) {h : T ⊆ Λ} {u : BoxTape Λ} {w : ↥T → SitePair}
    {M : BoxMask Λ} {d : ↥Λ → ℤ}
    (hu : HasFlux u 0 0) (hw : BoxFits h u w) (hm : InternalMask M) (hc : ClosedOn h M w)
    (hd : ∀ x, selectedIn M u x = d x) :
    decoratedMass β Λ T h 0 0 (u,w) = decoratedMass β Λ T h d d (switchBox M u,w) := by
  change numberedMass β Λ 0 0 u * (boxPairingKernel h u).real {w} =
    numberedMass β Λ d d (switchBox M u) * (boxPairingKernel h (switchBox M u)).real {w}
  rw [numberedMass_switchBox β hu hm hd,boxPairingKernel_mass,boxPairingKernel_mass]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun x _ =>
    siteLaw_mass_eq (hw x) ((hw x).switchBox (hc x)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
