module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh.Cost
import Mathlib.Tactic

/-! The conditional distribution of all fresh centers factors by
edge, with the two layers kept together. The likelihood of a
single row is uniformly bounded by a constant depending only on β. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh

open MeasureTheory Finset
open Four.Stream
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ENNReal

variable {E : Type} [DecidableEq E] {β C : ℝ}

def column (β C : ℝ) (I : Finset E) (e : E) (z : Bool → ℂ) :=
  if e ∈ I then Fill.cap β C z else 1

def row (β C : ℝ) (I : Finset E) (e : E) :=
  (Fill.row β).withDensity fun z => ENNReal.ofReal (column β C I e z)

theorem measurable_column (β C : ℝ) (I : Finset E) (e : E) :
    Measurable (column β C I e) := by
  unfold column
  by_cases he : e ∈ I
  · simpa only [ite_eq_left he] using Fill.measurable_cap β C
  simp only [ite_eq_right he]
  exact measurable_const

theorem column_nonneg (β C : ℝ) (I : Finset E) (e : E) (z : Bool → ℂ) :
    0 ≤ column β C I e z := by
  unfold column
  split_ifs
  exacts [Fill.cap_nonneg _ _ _, zero_le_one]

theorem row_probability (hβ : 0 < β) (hC : 1 ≤ C) (I : Finset E) (e : E) :
    IsProbabilityMeasure (row β C I e) := by
  refine ⟨?_⟩
  rw [row, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  by_cases he : e ∈ I
  · simp only [column, ite_eq_left he]
    exact Fill.cap_unit hβ (zero_lt_one.trans_le hC)
  simp [column, he]

theorem row_le (hβ : 0 < β) (hC : 1 ≤ C) (I : Finset E) (e : E) :
    row β C I e ≤ ENNReal.ofReal (scale β) • Fill.row β := by
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [row, withDensity_apply _ hS, smul_apply, smul_eq_mul, ← setLIntegral_const]
  refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
  unfold column
  split_ifs
  exacts [Fill.cap_le hβ hC _, one_le_scale _]

variable [Fintype E]

def centers (β C : ℝ) (I : Finset E) : Measure (Center E → ℂ) :=
  (Measure.pi fun _ : Center E => Normal.gauss β 0).withDensity
    fun x => ENNReal.ofReal (Fill.weight β C I x)

omit [DecidableEq E] in
theorem centers_probability (hβ : 0 < β) (hC : 1 ≤ C) (I : Finset E) :
    IsProbabilityMeasure (centers β C I) := by
  refine ⟨?_⟩
  rw [centers, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact Fill.lintegral_weight hβ (zero_lt_one.trans_le hC) I

theorem rows_preserving (hβ : 0 < β) (hC : 1 ≤ C) (I : Finset E) :
    MeasurePreserving (MeasurableEquiv.curry E Bool ℂ) (centers β C I)
      (Measure.pi (row β C I)) := by
  have : ∀ e : E, IsProbabilityMeasure (row β C I e) := row_probability hβ hC I
  have h := pi_density (M := row β C I) (ν := Fill.row β)
    (measurable_column β C I) (column_nonneg β C I) (fun _ => rfl)
  rw [h]
  have hm : Measurable fun z : E → Bool → ℂ => ∏ e, column β C I e (z e) :=
    Finset.measurable_prod _ fun e _ => (measurable_column β C I e).comp (measurable_pi_apply e)
  refine Normal.preserving_density (Convert.curry_preserving E Bool (Normal.gauss β 0))
    hm.ennreal_ofReal fun z => ?_
  simp only [column, prod_ite_mem, univ_inter]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh
end
