module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.TorusLimit
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Analysis.Convex.Integral

/-! Small homogeneous fields on a finite quotient.
The upper directional pressure estimate is the tilted Jensen
inequality of os/vector/trade.md (4), in the field direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Filter

variable {N : ℕ+} {i j : Fin N}

variable {T : Type} [AddCommGroup T] [Fintype T]

def total (e : Fin N) (η : PeriodicConfig N T) : ℝ := ∑ t, (η t).val e

theorem continuous_total (e : Fin N) (T : Type) [Fintype T] :
    Continuous (total (T := T) e) :=
  continuous_finsetSum _ fun t _ => (EuclideanSpace.proj e).continuous.comp
    (continuous_subtypeVal.comp (continuous_apply t))

theorem total_shift (e : Fin N) (a : T) (η : PeriodicConfig N T) :
    total e (torusShift a η) = total e η :=
  Equiv.sum_comp (Equiv.addLeft a) (fun t => (η t).val e)

variable (β : ℝ) (q : Site →+ T) (e : Fin N) (h : ℝ)

/-- The ratio of the field and the zero-field partition functions. -/
def fieldFactor : ℝ :=
  ∫ η, Real.exp (h * total e η) ∂(torusLaw N β q).toMeasure

theorem fieldFactor_pos : 0 < fieldFactor β q e h :=
  integral_exp_pos (((continuous_total e T).const_mul h).rexp.integrable_of_hasCompactSupport
    (.of_compactSpace _))

def fieldLaw : ProbabilityMeasure (PeriodicConfig N T) :=
  ⟨(torusLaw N β q).toMeasure.tilted fun η => h * total e η,
    isProbabilityMeasure_tilted
      (((continuous_total e T).const_mul h).rexp.integrable_of_hasCompactSupport
        (.of_compactSpace _))⟩

theorem integral_fieldLaw (F : PeriodicConfig N T → ℝ) :
    (∫ η, F η ∂(fieldLaw β q e h).toMeasure) =
      (∫ η, F η * Real.exp (h * total e η) ∂(torusLaw N β q).toMeasure) /
        fieldFactor β q e h := by
  rw [fieldLaw,ProbabilityMeasure.coe_mk,integral_tilted,← integral_div]
  apply integral_congr_ae
  filter_upwards with η
  rw [smul_eq_mul,mul_comm,mul_div_assoc]
  rfl

theorem stationary_fieldLaw : StationaryPeriod (fieldLaw β q e h) := by
  intro a
  refine ⟨(continuous_torusShift N a).measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (continuous_torusShift N a).measurable.aemeasurable
    F.continuous.aestronglyMeasurable,integral_fieldLaw,integral_fieldLaw]
  have he := (stationary_torusLaw N β q).integral_shift a
    (F.continuous.mul ((continuous_total e T).const_mul h).rexp)
  change (∫ η, F (torusShift a η) * Real.exp (h * total e (torusShift a η))
    ∂(torusLaw N β q).toMeasure) = _ at he
  simp only [total_shift,Pi.mul_apply] at he
  rw [he]

def fieldState : ProbabilityMeasure (SpinConfiguration N) :=
  periodLaw q (fieldLaw β q e h)

theorem stationary_fieldState : IsTranslationInvariant (fieldState β q e h) :=
  stationary_periodLaw q (stationary_fieldLaw _ _ _ _)

theorem integral_total :
    (∫ η, total e η ∂(fieldLaw β q e h).toMeasure) =
      (Fintype.card T : ℝ) * magnetization (fieldState β q e h) e := by
  have hc (x : T) : Continuous fun η : PeriodicConfig N T => (η x).val e :=
    (EuclideanSpace.proj e).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  have he (x : T) : (∫ η, (η x).val e ∂(fieldLaw β q e h).toMeasure) =
      magnetization (fieldState β q e h) e := by
    have hs := (stationary_fieldLaw β q e h).integral_shift x (hc 0)
    have h0 : Continuous fun σ : SpinConfiguration N => (σ 0).val e :=
      (EuclideanSpace.proj e).continuous.comp (continuous_spin N 0)
    rw [magnetization_apply,fieldState,integral_periodLaw q _ h0]
    simpa only [torusShift,add_zero,extendPeriod,map_zero] using hs
  unfold total
  rw [integral_finsetSum _ (fun x _ => (hc x).integrable_of_hasCompactSupport
    (.of_compactSpace _))]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem fieldFactor_le :
    fieldFactor β q e h ≤
      Real.exp (h * ((Fintype.card T : ℝ) * magnetization (fieldState β q e h) e)) := by
  let f := fun η : PeriodicConfig N T => h * total e η
  have hc : Continuous (-f) := ((continuous_total e T).const_mul h).neg
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (μ := (fieldLaw β q e h).toMeasure) (f := -f) (Eventually.of_forall fun _ => Set.mem_univ _)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hc.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  have he : (∫ η, Real.exp ((-f) η) ∂(fieldLaw β q e h).toMeasure) =
      (fieldFactor β q e h)⁻¹ := by
    change (∫ η, Real.exp ((-f) η) ∂(torusLaw N β q).toMeasure.tilted f) = _
    rw [integral_exp_tilted,add_neg_cancel]
    simp [f,fieldFactor]
  rw [he] at hj
  simp only [Pi.neg_apply,f,integral_neg,integral_const_mul,integral_total,Real.exp_neg] at hj
  exact (inv_le_inv₀ (Real.exp_pos _) (fieldFactor_pos β q e h)).mp hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
