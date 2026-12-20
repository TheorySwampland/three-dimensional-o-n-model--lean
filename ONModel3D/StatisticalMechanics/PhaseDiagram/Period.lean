module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.MeanBound
import Mathlib.Analysis.Convex.Integral

/-! Periodic extensions and finite translation orbits. The stationary
mean tests on the full lattice reproduce the exact vector average on
each finite orbit, before taking any thermodynamic limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open scoped ENNReal

abbrev PeriodicConfig (N : ℕ+) (T : Type) := T → Spin N

variable {N : ℕ+} {T : Type} [AddCommGroup T]

def torusShift (t : T) (η : PeriodicConfig N T) : PeriodicConfig N T := fun x => η (t+x)

def extendPeriod (p : Site →+ T) (η : PeriodicConfig N T) : SpinConfiguration N :=
  fun x => η (p x)

theorem continuous_torusShift (N : ℕ+) (t : T) : Continuous (torusShift (N := N) t) :=
  continuous_pi fun x => continuous_apply (t+x)

theorem continuous_extendPeriod (N : ℕ+) (p : Site →+ T) : Continuous (extendPeriod (N := N) p) :=
  continuous_pi fun x => continuous_apply (p x)

theorem shift_extendPeriod (p : Site →+ T) (a : Site) (η : PeriodicConfig N T) :
    shift a (extendPeriod p η) = extendPeriod p (torusShift (p a) η) := by
  funext x
  simp [shift,extendPeriod,torusShift]

variable [Fintype T]

def periodLaw (p : Site →+ T) (ρ : ProbabilityMeasure (PeriodicConfig N T)) :
    ProbabilityMeasure (SpinConfiguration N) :=
  ρ.map (extendPeriod p)

theorem integral_periodLaw (p : Site →+ T) (ρ : ProbabilityMeasure (PeriodicConfig N T))
    {F : SpinConfiguration N → ℝ} (hc : Continuous F) :
    (∫ σ, F σ ∂(periodLaw p ρ).toMeasure) = ∫ η, F (extendPeriod p η) ∂ρ.toMeasure := by
  rw [periodLaw, ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_extendPeriod N p).measurable.aemeasurable hc.aestronglyMeasurable]

def StationaryPeriod (ρ : ProbabilityMeasure (PeriodicConfig N T)) : Prop :=
  ∀ t : T, MeasurePreserving (torusShift t) ρ.toMeasure ρ.toMeasure

theorem stationary_periodLaw (p : Site →+ T) {ρ : ProbabilityMeasure (PeriodicConfig N T)}
    (ht : StationaryPeriod ρ) : IsTranslationInvariant (periodLaw p ρ) := by
  intro a
  refine ⟨(continuous_shift a).measurable,?_⟩
  change (periodLaw p ρ).toMeasure.map (shift a) = _
  have he : shift a ∘ extendPeriod (N := N) p = extendPeriod p ∘ torusShift (p a) :=
    funext (shift_extendPeriod p a)
  rw [periodLaw, ProbabilityMeasure.toMeasure_map,Measure.map_map (continuous_shift a).measurable
    (continuous_extendPeriod N p).measurable,he,
    ← Measure.map_map (continuous_extendPeriod N p).measurable (ht (p a)).measurable,
    (ht (p a)).map_eq]

def orbitLaw (p : Site →+ T) (η : PeriodicConfig N T) :
    ProbabilityMeasure (SpinConfiguration N) :=
  ⟨(Fintype.card T : ℝ≥0∞)⁻¹ • ∑ t : T, Measure.dirac (extendPeriod p (torusShift t η)),by
    constructor
    rw [smul_apply,smul_eq_mul,← Measure.sum_fintype,Measure.sum_apply _ MeasurableSet.univ,
      tsum_fintype]
    simp [ENNReal.inv_mul_cancel]⟩

theorem integral_orbitLaw (p : Site →+ T) (η : PeriodicConfig N T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : SpinConfiguration N → E) :
    (∫ σ, F σ ∂(orbitLaw p η).toMeasure) =
      (Fintype.card T : ℝ)⁻¹ • ∑ t : T, F (extendPeriod p (torusShift t η)) := by
  change (∫ σ, F σ ∂((Fintype.card T : ℝ≥0∞)⁻¹ •
    ∑ t : T, Measure.dirac (extendPeriod p (torusShift t η)))) = _
  rw [integral_smul_measure,integral_finsetSum_measure
    (fun t _ => integrable_dirac (by simp)),ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp only [integral_dirac]

theorem stationary_orbitLaw (p : Site →+ T) (η : PeriodicConfig N T) :
    IsTranslationInvariant (orbitLaw p η) := by
  apply (translationInvariant_iff _).mpr
  intro a
  apply ext_of_observe
  intro S F
  rw [integral_translate _ _ (observe F).continuous,integral_orbitLaw,integral_orbitLaw]
  have he (t : T) : shift a (extendPeriod p (torusShift t η)) =
      extendPeriod p (torusShift (t + p a) η) := by
    rw [shift_extendPeriod]
    funext x
    simp only [extendPeriod,torusShift,add_assoc]
  simp only [he]
  exact congrArg ((Fintype.card T : ℝ)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.addRight (p a)) fun t => observe F (extendPeriod p (torusShift t η)))

def torusMean (η : PeriodicConfig N T) : SpinSpace N :=
  (Fintype.card T : ℝ)⁻¹ • ∑ t : T, (η t).val

theorem magnetization_orbitLaw (p : Site →+ T) (η : PeriodicConfig N T) :
    magnetization (orbitLaw p η) = torusMean η := by
  rw [magnetization,integral_orbitLaw]
  simp [torusMean,extendPeriod,torusShift]

theorem norm_torusMean_le_test (p : Site →+ T) (η : PeriodicConfig N T)
    {F : C(SpinConfiguration N,SpinSpace N)} (hf : F ∈ meanTests N) :
    ‖torusMean η‖ ^ 2 ≤ (Fintype.card T : ℝ)⁻¹ *
      ∑ t : T, ‖F (extendPeriod p (torusShift t η))‖ ^ 2 := by
  have hc : ConvexOn ℝ Set.univ (fun x : SpinSpace N => ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  have hj := hc.map_integral_le ((continuous_norm.pow 2).continuousOn) isClosed_univ
    (Eventually.of_forall (fun _ => Set.mem_univ _))
    (μ := (orbitLaw p η).toMeasure)
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((F.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [hf.2 _ (stationary_orbitLaw p η), magnetization_orbitLaw,integral_orbitLaw,
    smul_eq_mul] at hj
  exact hj
theorem continuous_torusMean (N : ℕ+) (T : Type) [Fintype T] :
    Continuous (torusMean (N := N) (T := T)) :=
  (continuous_const (y := (Fintype.card T : ℝ)⁻¹)).smul
    (continuous_finsetSum (Finset.univ : Finset T) fun t _ =>
      (show Continuous fun η : PeriodicConfig N T => (η t).val from
        continuous_subtypeVal.comp (continuous_apply t)))

theorem StationaryPeriod.integral_shift {ρ : ProbabilityMeasure (PeriodicConfig N T)}
    (ht : StationaryPeriod ρ) (t : T) {F : PeriodicConfig N T → ℝ} (hf : Continuous F) :
    (∫ η, F (torusShift t η) ∂ρ.toMeasure) = ∫ η, F η ∂ρ.toMeasure := by
  rw [← integral_map (ht t).aemeasurable hf.aestronglyMeasurable,(ht t).map_eq]

/-- A macroscopic zero mode bounds every mean-test second moment below.
The estimate holds on a single torus, uniform in the test. -/
theorem integral_torusMean_le_test (p : Site →+ T) {ρ : ProbabilityMeasure (PeriodicConfig N T)}
    (ht : StationaryPeriod ρ) {F : C(SpinConfiguration N,SpinSpace N)} (hf : F ∈ meanTests N) :
    (∫ η, ‖torusMean η‖ ^ 2 ∂ρ.toMeasure) ≤
      ∫ σ, ‖F σ‖ ^ 2 ∂(periodLaw p ρ).toMeasure := by
  let G := fun η => ‖F (extendPeriod p η)‖ ^ 2
  have hc : Continuous G := (F.continuous.comp (continuous_extendPeriod N p)).norm.pow 2
  have hi (t : T) : Integrable (fun η => G (torusShift t η)) ρ.toMeasure :=
    (hc.comp (continuous_torusShift N t)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : (∫ η, (Fintype.card T : ℝ)⁻¹ * ∑ t : T, G (torusShift t η) ∂ρ.toMeasure) =
      ∫ η, G η ∂ρ.toMeasure := by
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
    simp only [ht.integral_shift _ hc,Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero (α := T))]
  rw [integral_periodLaw p ρ (F := fun σ => ‖F σ‖ ^ 2) (F.continuous.norm.pow 2)]
  refine le_of_le_of_eq (integral_mono ?_ ?_ (fun η => norm_torusMean_le_test p η hf)) he
  · exact ((continuous_torusMean N T).norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · exact (integrable_finsetSum _ fun i _ => hi i).const_mul _


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
