module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergencePair
public import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! The finite-volume law first samples the two independent currents,
then independently numbers each bond conditional on its four counts.
The explicit formula for its atoms is the zero-divergence numbered weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory

variable {E : Type}

theorem measurable_readCounts (c : Colour) : Measurable (readCounts (E := E) c) :=
  Measurable.of_eval fun a =>
    (measurable_of_countable (fun u : BondTape => tally u (c,a.2))).comp
      (measurable_pi_apply a.1)

def readPair (u : E → BondTape) : (Arrow E → ℕ) × (Arrow E → ℕ) :=
  (readCounts .red u,readCounts .blue u)

theorem measurable_readPair : Measurable (readPair (E := E)) :=
  (measurable_readCounts .red).prodMk (measurable_readCounts .blue)

theorem readPair_tag (r b : Arrow E → ℕ) (t : ∀ e, Fibre (joint r b e)) :
    readPair (fun e => tag (t e)) = (r,b) :=
  Prod.ext (readCounts_red_tag r b t) (readCounts_blue_tag r b t)

variable [Fintype E]

def drawBox (k : E → Kind → ℕ) : ProbabilityMeasure (E → BondTape) :=
  ProbabilityMeasure.pi fun e => draw (k e)

theorem drawBox_map (k : E → Kind → ℕ) :
    (drawBox k).toMeasure = (independent k).toMeasure.map (fun t e => tag (t e)) := by
  simp only [drawBox,independent,ProbabilityMeasure.toMeasure_pi,draw,ProbabilityMeasure.toMeasure_map]
  exact (Measure.pi_map_pi (μ := fun e => (uniform (k e)).toMeasure)
    (f := fun e => tag (k := k e)) (fun _ => (measurable_of_countable _).aemeasurable)).symm

theorem drawBox_readPair (p : (Arrow E → ℕ) × (Arrow E → ℕ)) :
    (drawBox (joint p.1 p.2)).toMeasure.map readPair = Measure.dirac p := by
  rw [drawBox_map,Measure.map_map measurable_readPair (measurable_of_countable _)]
  have he : readPair ∘ (fun (t : ∀ e, Fibre (joint p.1 p.2 e)) e => tag (t e)) =
      fun _ => p := funext fun t => readPair_tag p.1 p.2 t
  rw [he,Measure.map_const,measure_univ,one_smul]

theorem drawBox_singleton_tag (k : E → Kind → ℕ) (t : ∀ e, Fibre (k e)) :
    (drawBox k).toMeasure {fun e => tag (t e)} = (independent k).toMeasure {t} := by
  let f := fun (s : ∀ e, Fibre (k e)) e => tag (s e)
  have hi : Function.Injective f := fun _ _ h => funext fun e => tag_injective (congrFun h e)
  have he : f ⁻¹' {f t} = {t} := by
    ext s
    exact hi.eq_iff
  rw [drawBox_map,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),he]

theorem drawBox_singleton_zero (p : (Arrow E → ℕ) × (Arrow E → ℕ)) (u : E → BondTape)
    (h : p ≠ readPair u) : (drawBox (joint p.1 p.2)).toMeasure {u} = 0 := by
  rw [drawBox_map,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  refine (congrArg _ (Set.preimage_singleton_eq_empty.mpr ?_)).trans measure_empty
  rintro ⟨t,rfl⟩
  exact h (readPair_tag p.1 p.2 t).symm

variable {β : ℝ}

/-- Number all copies after drawing a red current and a blue current independently. -/
def numberedLaw (hβ : 0 ≤ β) (Λ : Finset Site) :
    ProbabilityMeasure (↥(incidentBonds Λ) → BondTape) :=
  ⟨((boxLaw .red hβ Λ).toMeasure.prod (boxLaw .blue hβ Λ).toMeasure).bind
    (fun p => (drawBox (joint p.1 p.2)).toMeasure),
    isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
      (Filter.Eventually.of_forall fun _ => (drawBox _).property)⟩

theorem numberedLaw_bind (hβ : 0 ≤ β) (Λ : Finset Site) :
    (numberedLaw hβ Λ).toMeasure =
      ((boxLaw .red hβ Λ).toMeasure.prod (boxLaw .blue hβ Λ).toMeasure).bind
        (fun p => (drawBox (joint p.1 p.2)).toMeasure) := rfl

theorem numberedLaw_readPair (hβ : 0 ≤ β) (Λ : Finset Site) :
    (numberedLaw hβ Λ).toMeasure.map readPair =
      (boxLaw .red hβ Λ).toMeasure.prod (boxLaw .blue hβ Λ).toMeasure := by
  rw [numberedLaw_bind,Measure.map_bind (measurable_of_countable _).aemeasurable
    measurable_readPair.aemeasurable]
  simp only [drawBox_readPair,Measure.bind_dirac]

theorem numberedLaw_extendCounts (hβ : 0 ≤ β) (Λ : Finset Site) :
    (numberedLaw hβ Λ).toMeasure.map
        (fun u => (extendCounts Λ (readCounts .red u),extendCounts Λ (readCounts .blue u))) =
      (volume .red hβ Λ).toMeasure.prod (volume .blue hβ Λ).toMeasure := by
  rw [volume,volume,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_prod_map _ _ (measurable_of_countable _) (measurable_of_countable _),
    ← numberedLaw_readPair,Measure.map_map (measurable_of_countable _) measurable_readPair]
  rfl

theorem numberedLaw_singleton_tag (hβ : 0 ≤ β) {Λ : Finset Site} (r b : Multiplicity Λ)
    (t : ∀ e, Fibre (joint r b e)) :
    (numberedLaw hβ Λ).toMeasure {fun e => tag (t e)} =
      (independent (joint r b)).toMeasure {t} *
        ((boxLaw .red hβ Λ).toMeasure {r} * (boxLaw .blue hβ Λ).toMeasure {b}) := by
  rw [numberedLaw_bind,Measure.bind_apply (measurableSet_singleton _)
    (measurable_of_countable _).aemeasurable,lintegral_countable',tsum_eq_single (r,b)]
  · rw [drawBox_singleton_tag,← Set.singleton_prod_singleton,Measure.prod_prod]
  · intro p hp
    rw [drawBox_singleton_zero p _ (by rw [readPair_tag]; exact hp),zero_mul]

theorem numberedLaw_singleton (hβ : 0 ≤ β) {Λ : Finset Site} (u : ↥(incidentBonds Λ) → BondTape) :
    (numberedLaw hβ Λ).toMeasure.real {u} = numberedMass β Λ 0 0 u := by
  obtain ⟨⟨⟨r,b⟩,t⟩,rfl⟩ := (tagEquiv ↥(incidentBonds Λ)).surjective u
  change (numberedLaw hβ Λ).toMeasure.real {fun e => tag (t e)} =
    numberedMass β Λ 0 0 (fun e => tag (t e))
  rw [numberedMass_tag,divergenceMass_zero .red hβ,divergenceMass_zero .blue hβ,
    measureReal_def,numberedLaw_singleton_tag,ENNReal.toReal_mul,ENNReal.toReal_mul]
  exact mul_comm _ _

theorem numberedLaw_support (hβ : 0 ≤ β) (Λ : Finset Site) :
    ∀ᵐ u ∂(numberedLaw hβ Λ).toMeasure,
      (∀ x : ↥Λ, divergence (extendCounts Λ (readCounts .red u)) x.val = 0) ∧
      (∀ x : ↥Λ, divergence (extendCounts Λ (readCounts .blue u)) x.val = 0) ∧
      BlueInside (readCounts .blue u) := by
  refine ae_iff_of_countable.mpr fun u hu => ?_
  have hn := (measureReal_ne_zero_iff (measure_ne_top _ _)).mpr hu
  rw [numberedLaw_singleton,numberedMass] at hn
  split at hn
  · assumption
  · exact (hn rfl).elim

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
