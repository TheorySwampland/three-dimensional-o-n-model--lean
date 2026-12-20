module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Exponential
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! Probability laws of sourceless directed currents and integrable
observables on these countable spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

namespace Current

open scoped ENNReal

section Discrete

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]
  {P : Measure X} {w F : X → ℝ} {c : ℝ}

theorem integral_of_weighted_sum (hp : ∀ x, P {x} = ENNReal.ofReal (w x))
    (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ F x)
    (hs : HasSum (fun x => F x * w x) c) : Integrable F P ∧ ∫ x, F x ∂P = c := by
  have he : (∫⁻ x, ENNReal.ofReal (F x) ∂P) = ENNReal.ofReal c := by
    rw [lintegral_countable',← hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg
      (fun x => mul_nonneg (hf x) (hw x)) hs.summable]
    exact tsum_congr fun x => by rw [hp,ENNReal.ofReal_mul (hf _)]
  have hm : AEStronglyMeasurable F P := (measurable_of_countable _).aestronglyMeasurable
  have hn : 0 ≤ᵐ[P] F := Eventually.of_forall hf
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hn).mpr (by rw [he]; exact ENNReal.ofReal_lt_top)⟩,?_⟩
  have hc : 0 ≤ c := by
    rw [← hs.tsum_eq]
    exact tsum_nonneg (fun x => mul_nonneg (hf x) (hw x))
  rw [integral_eq_lintegral_of_nonneg_ae hn hm,he,ENNReal.toReal_ofReal hc]

end Discrete

variable {I E : Type} [Fintype I] [Fintype E] {A : E → ℝ}

def pmf (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) : PMF (Arrow E → ℕ) :=
  ⟨fun m => ENNReal.ofReal (mass q A 1 m),by
    have he : ∑' m, ENNReal.ofReal (mass q A 1 m) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (mass_nonneg q ha 1) (hasSum_mass_one q A).summable,
        (hasSum_mass_one q A).tsum_eq,ENNReal.ofReal_one]
    exact he ▸ CompleteLattice.summable.hasSum⟩

def law (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) : ProbabilityMeasure (Arrow E → ℕ) :=
  ⟨(pmf q ha).toMeasure,inferInstance⟩

theorem law_singleton (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (m : Arrow E → ℕ) :
    (law q ha).toMeasure {m} = ENNReal.ofReal (mass q A 1 m) :=
  (pmf q ha).toMeasure_apply_singleton m (measurableSet_singleton m)

theorem law_mass (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (m : Arrow E → ℕ) :
    (law q ha).toMeasure.real {m} = mass q A 1 m := by
  rw [measureReal_def,law_singleton,ENNReal.toReal_ofReal (mass_nonneg q ha _ _)]

theorem law_falling (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (k : Arrow E → ℕ) :
    Integrable (fun m => falling m k) (law q ha).toMeasure ∧
      (∫ m, falling m k ∂(law q ha).toMeasure) =
        ratePower (rate A) k * fourier q A (monomial (direction q) k) := by
  have h := hasSum_falling q A 1 k
  rw [one_mul] at h
  exact integral_of_weighted_sum (law_singleton q ha) (mass_nonneg q ha 1)
    (fun m => falling_nonneg m k) h

theorem law_arrow (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (a : Arrow E) :
    Integrable (fun m => (m a : ℝ)) (law q ha).toMeasure ∧
      (∫ m, (m a : ℝ) ∂(law q ha).toMeasure) = rate A a * fourier q A (direction q a) := by
  classical
  have h := hasSum_count q A 1 a
  rw [one_mul] at h
  exact integral_of_weighted_sum (law_singleton q ha) (mass_nonneg q ha 1)
    (fun _ => Nat.cast_nonneg _) h

theorem law_exponential (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (t : E → ℝ) :
    Integrable (fun m => Real.exp (exponent t m)) (law q ha).toMeasure ∧
      (∫ m, Real.exp (exponent t m) ∂(law q ha).toMeasure) =
        partition q (bias A t) 1 / partition q A 1 :=
  integral_of_weighted_sum (law_singleton q ha) (mass_nonneg q ha 1)
    (fun _ => (Real.exp_pos _).le) (hasSum_exponential q A t)

theorem law_exponential_bound (q : E → Charge I) (ha : ∀ e, 0 ≤ A e)
    {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) :
    (∫ m, Real.exp (exponent t m) ∂(law q ha).toMeasure) ≤
      Real.exp (∑ e, A e * (Real.exp (t e) - 1)) := by
  rw [(law_exponential q ha t).2,← (hasSum_exponential q A t).tsum_eq]
  exact exponential_bound q ha ht


theorem fourier_inv (q : E → Charge I) (A : E → ℝ) (p : Charge I) :
    fourier q A p⁻¹ = fourier q A p := by
  unfold fourier coefficient
  apply congrArg (· / partition q A 1)
  apply integral_congr_ae
  filter_upwards with x
  change re (p x)⁻¹ * _ = _
  simp [re]

theorem fourier_le_one (q : E → Charge I) (A : E → ℝ) (p : Charge I) : fourier q A p ≤ 1 := by
  rw [fourier,div_le_iff₀ (partition_pos _ _ _),one_mul]
  have hw := continuous_angleWeight q A 1
  apply integral_mono (((continuous_re.comp (map_continuous p)).mul hw).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (hw.integrable_of_hasCompactSupport (.of_compactSpace _))
  intro x
  exact mul_le_of_le_one_left (Real.exp_pos _).le ((Complex.re_le_norm _).trans_eq (Circle.norm_coe _))

theorem law_count (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (e : E) :
    Integrable (fun m => (count m e : ℝ)) (law q ha).toMeasure ∧
      (∫ m, (count m e : ℝ) ∂(law q ha).toMeasure) = A e * fourier q A (q e) := by
  obtain ⟨hi,hp⟩ := law_arrow q ha (e,true)
  obtain ⟨hj,hm⟩ := law_arrow q ha (e,false)
  simp only [count,Nat.cast_add]
  refine ⟨hi.add hj,?_⟩
  rw [integral_add hi hj,hp,hm]
  change A e / 2 * fourier q A (q e) + A e / 2 * fourier q A (q e)⁻¹ = _
  rw [fourier_inv,← add_mul,add_halves]

theorem law_falling_le (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (k : Arrow E → ℕ) :
    (∫ m, falling m k ∂(law q ha).toMeasure) ≤ ratePower (rate A) k := by
  rw [(law_falling q ha k).2]
  exact mul_le_of_le_one_right (ratePower_nonneg (rate_nonneg ha) k) (fourier_le_one _ _ _)

end Current

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
