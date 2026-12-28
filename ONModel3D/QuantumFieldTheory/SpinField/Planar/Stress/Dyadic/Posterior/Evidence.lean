module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Definition
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! A lower bound on the marginal density of an arbitrary Gaussian report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

open Filter

/-- Prior estimates for one scalar signal or normalized velocity. -/
structure Controlled (ν : ProbabilityMeasure Ω) (c B : ℝ) (X : Ω → ℝ) : Prop where
  measurable : Measurable X
  integrable_sq : Integrable (fun ω => (X ω) ^ 2) ν.toMeasure
  sq : (∫ ω, (X ω) ^ 2 ∂ν.toMeasure) ≤ B
  integrable_exp : Integrable (fun ω => Real.exp (c * (X ω) ^ 2)) ν.toMeasure
  exp : (∫ ω, Real.exp (c * (X ω) ^ 2) ∂ν.toMeasure) ≤ B

variable {ν : ProbabilityMeasure Ω} {c B : ℝ} {S : I → Ω → ℝ} {X : Ω → ℝ}

/-- Squared scale of the vector of observations, including the table size. -/
def size (y : I → ℝ) : ℝ := 1 + (∑ i, (y i) ^ 2) + Fintype.card I

theorem one_le_size (y : I → ℝ) : 1 ≤ size y := by
  unfold size
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)

theorem size_pos (y : I → ℝ) : 0 < size y :=
  zero_lt_one.trans_le (one_le_size y)

theorem sq_le_size (y : I → ℝ) (i : I) : (y i) ^ 2 ≤ size y :=
  (Finset.single_le_sum (f := fun j => (y j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
    (le_add_of_le_of_nonneg (le_add_of_nonneg_left one_pos.le) (by positivity))

omit [MeasurableSpace Ω] in
theorem likelihood_pos (S : I → Ω → ℝ) (y : I → ℝ) (ω : Ω) :
    0 < likelihood S y ω := Real.exp_pos _

omit [MeasurableSpace Ω] in
theorem likelihood_le_one (S : I → Ω → ℝ) (y : I → ℝ) (ω : Ω) :
    likelihood S y ω ≤ 1 := by
  unfold likelihood
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num))

theorem measurable_likelihood (hS : ∀ i, Measurable (S i)) (y : I → ℝ) :
    Measurable (likelihood S y) :=
  ((Finset.measurable_fun_sum _ (fun i _ =>
    (measurable_const.sub (hS i)).pow_const 2)).neg.div_const _).exp

theorem integrable_likelihood (ν : ProbabilityMeasure Ω) (hS : ∀ i, Measurable (S i))
    (y : I → ℝ) : Integrable (likelihood S y) ν.toMeasure :=
  (integrable_const (1 : ℝ)).mono_nonneg (measurable_likelihood hS y).aestronglyMeasurable
    (Eventually.of_forall fun ω => (likelihood_pos S y ω).le)
    (Eventually.of_forall (likelihood_le_one S y))

theorem evidence_pos (ν : ProbabilityMeasure Ω) (hS : ∀ i, Measurable (S i))
    (y : I → ℝ) : 0 < ∫ ω, likelihood S y ω ∂ν.toMeasure := by
  rw [integral_pos_iff_support_of_nonneg (fun ω => (likelihood_pos S y ω).le)
    (integrable_likelihood ν hS y)]
  have he : Function.support (likelihood S y) = Set.univ :=
    Set.eq_univ_of_forall fun ω => (likelihood_pos S y ω).ne'
  rw [he, measure_univ]
  exact zero_lt_one

omit [MeasurableSpace Ω] in
private theorem lower_point (S : I → Ω → ℝ) (y : I → ℝ) (ω : Ω) :
    Real.exp (-((∑ i, (y i) ^ 2) + ∑ i, (S i ω) ^ 2)) ≤ likelihood S y ω := by
  unfold likelihood
  apply Real.exp_le_exp.mpr
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (y i + S i ω)]

/-- Jensen's lower bound uses the *prior* signal variances, independently
of the distribution that produced the observations. -/
theorem evidence_lower (hS : ∀ i, Measurable (S i))
    (hi : ∀ i, Integrable (fun ω => S i ω ^ 2) ν.toMeasure)
    (hB : ∀ i, (∫ ω, S i ω ^ 2 ∂ν.toMeasure) ≤ B) (y : I → ℝ) :
    Real.exp (-((∑ i, (y i) ^ 2) + Fintype.card I * B)) ≤
      ∫ ω, likelihood S y ω ∂ν.toMeasure := by
  let f (ω : Ω) := -((∑ i, (y i) ^ 2) + ∑ i, (S i ω) ^ 2)
  have hf : Integrable f ν.toMeasure :=
    ((integrable_const _).add (integrable_finsetSum _ (fun i _ => hi i))).neg
  have hl := integrable_likelihood ν hS y
  have he : Integrable (Real.exp ∘ f) ν.toMeasure :=
    hl.mono_nonneg (Real.continuous_exp.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) (Eventually.of_forall (lower_point S y))
  refine le_trans ?_ ((convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Eventually.of_forall fun _ => Set.mem_univ _) hf he).trans
      (integral_mono he hl (lower_point S y)))
  apply Real.exp_le_exp.mpr
  dsimp [f]
  rw [integral_neg, integral_add (integrable_const _)
    (integrable_finsetSum _ (fun i _ => hi i)), integral_const, probReal_univ, one_smul,
    integral_finsetSum _ (fun i _ => hi i)]
  apply neg_le_neg
  apply add_le_add_right
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hB i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
