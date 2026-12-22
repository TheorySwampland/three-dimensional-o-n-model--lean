module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyAtom

/-!
# A single directed XY current with a prescribed insertion

The mass in `XY.Current` uses the vacuum partition function. For the ordinary
arm we need a probability law with the partition function of the *same*
source in the denominator. No auxiliary current is introduced.

See `xy-threshold/arm.md`, the section on the two ends of the physical
current, at revision `19bf1bfcad95738e7154371744b06b6fae5309c5`.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open MeasureTheory StatisticalMechanics.PhaseDiagram.XY
open StatisticalMechanics.PhaseDiagram.XY.Current
open scoped ENNReal

variable {I E B : Type} [Fintype I] [Fintype E] {A : E → ℝ} {p : Charge I}

/-- The coefficient must be positive to normalize the prescribed sector. -/
def sourcePMF (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (hp : 0 < fourier q A p) :
    PMF (Arrow E → ℕ) :=
  ⟨fun m => ENNReal.ofReal (mass q A p m / fourier q A p), by
    have hs := (hasSum_mass q A p).div_const (fourier q A p)
    rw [div_self hp.ne'] at hs
    have he : ∑' m, ENNReal.ofReal (mass q A p m / fourier q A p) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun m => div_nonneg (mass_nonneg q ha p m) hp.le) hs.summable, hs.tsum_eq,
        ENNReal.ofReal_one]
    exact he ▸ CompleteLattice.summable.hasSum⟩

/-- The physical current conditioned on its charge, with no pairing read yet. -/
def sourceLaw (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (hp : 0 < fourier q A p) :
    ProbabilityMeasure (Arrow E → ℕ) := ⟨(sourcePMF q ha hp).toMeasure, inferInstance⟩

theorem sourceLaw_singleton (q : E → Charge I) (ha : ∀ e, 0 ≤ A e)
    (hp : 0 < fourier q A p) (m : Arrow E → ℕ) :
    (sourceLaw q ha hp).toMeasure {m} = ENNReal.ofReal (mass q A p m / fourier q A p) :=
  (sourcePMF q ha hp).toMeasure_apply_singleton m (measurableSet_singleton m)

theorem sourceLaw_mass (q : E → Charge I) (ha : ∀ e, 0 ≤ A e)
    (hp : 0 < fourier q A p) (m : Arrow E → ℕ) :
    (sourceLaw q ha hp).toMeasure.real {m} = mass q A p m / fourier q A p := by
  rw [measureReal_def, sourceLaw_singleton,
    ENNReal.toReal_ofReal (div_nonneg (mass_nonneg q ha p m) hp.le)]

theorem sourceLaw_sector (q : E → Charge I) (ha : ∀ e, 0 ≤ A e)
    (hp : 0 < fourier q A p) (m : Arrow E → ℕ) :
    (sourceLaw q ha hp).toMeasure.real {m} =
      sector (direction q) (rate A) p m / coefficient q A p := by
  rw [sourceLaw_mass, mass, fourier, div_div_div_cancel_right₀ (partition_pos _ _ _).ne']

theorem sourceLaw_support (q : E → Charge I) (ha : ∀ e, 0 ≤ A e)
    (hp : 0 < fourier q A p) :
    ∀ᵐ m ∂(sourceLaw q ha hp).toMeasure, p * monomial (direction q) m = 1 := by
  refine ae_iff_of_countable.mpr fun m hm => ?_
  by_contra h
  apply hm
  rw [sourceLaw_singleton]
  simp [mass, sector, h]

theorem sourceLaw_vacuum (q : E → Charge I) (ha : ∀ e, 0 ≤ A e)
    (hp : 0 < fourier q A 1) : sourceLaw q ha hp = law q ha := by
  apply Subtype.ext
  apply Measure.ext_of_singleton
  intro m
  change (sourceLaw q ha hp).toMeasure {m} = (law q ha).toMeasure {m}
  rw [sourceLaw_singleton, law_singleton, fourier_one, div_one]

/-- Delete arbitrary labelled arrows. The remaining current sees their
charge, while the denominator keeps the original source. -/
theorem sourceLaw_falling (q : E → Charge I) (ha : ∀ e, 0 ≤ A e)
    (hp : 0 < fourier q A p) (k : Arrow E → ℕ) :
    Integrable (fun m => falling m k) (sourceLaw q ha hp).toMeasure ∧
      (∫ m, falling m k ∂(sourceLaw q ha hp).toMeasure) =
        ratePower (rate A) k * (fourier q A (p * monomial (direction q) k) / fourier q A p) := by
  refine integral_of_weighted_sum (sourceLaw_singleton q ha hp)
    (fun m => div_nonneg (mass_nonneg q ha p m) hp.le) (fun m => falling_nonneg m k) ?_
  simpa only [mul_div_assoc] using (hasSum_falling q A p k).div_const (fourier q A p)

theorem sourceLaw_falling_restrict [Fintype B] (q : E → Charge I) (ha : ∀ e, 0 ≤ A e)
    (hp : 0 < fourier q A p) (j : B ↪ Arrow E) (k : B → ℕ) :
    Integrable (fun m => falling (m ∘ j) k) (sourceLaw q ha hp).toMeasure ∧
      (∫ m, falling (m ∘ j) k ∂(sourceLaw q ha hp).toMeasure) =
        ratePower (rate A ∘ j) k *
          (fourier q A (p * monomial (direction q ∘ j) k) / fourier q A p) := by
  simpa only [falling_pad, ratePower_pad, monomial_pad] using
    sourceLaw_falling q ha hp (pad j k)

/-- The one-arrow mean used to control the count in a fixed neighborhood. -/
theorem sourceLaw_arrow (q : E → Charge I) (ha : ∀ e, 0 ≤ A e)
    (hp : 0 < fourier q A p) (a : Arrow E) :
    Integrable (fun m => (m a : ℝ)) (sourceLaw q ha hp).toMeasure ∧
      (∫ m, (m a : ℝ) ∂(sourceLaw q ha hp).toMeasure) =
        rate A a * (fourier q A (p * direction q a) / fourier q A p) := by
  classical
  simpa only [falling_single, ratePower_single, monomial_single, pow_one] using
    sourceLaw_falling q ha hp (Pi.single a 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
end
