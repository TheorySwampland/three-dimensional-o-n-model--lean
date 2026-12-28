module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Interpolate

/-! Interpolation across a common public design. No independence of
the two cutoffs or of different terms in a table is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain

variable {A : Type} [MeasurableSpace A] {P : Measure A} [IsProbabilityMeasure P]
    {μ : FieldLaw 2} {X Y : A → Field 2 → ℝ} {C D R : ℝ}

theorem square_average {F : A → Space μ} (hf : StronglyMeasurable F) {K : ℝ}
    (hb : ∀ a, ‖F a‖ ≤ K) :
    ‖∫ a, F a ∂P‖^2 ≤ ∫ a, ‖F a‖^2 ∂P :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm F) 2).trans
    (StatisticalMechanics.Stiffness.Stem.sq_integral_le (MemLp.of_bound
      hf.norm.aestronglyMeasurable K (Eventually.of_forall fun a =>
        (Real.norm_of_nonneg (norm_nonneg _)).le.trans (hb a))))

theorem mean_abs_integrable {x : Point 2} {r s : ℝ}
    (hX : Measurable (fun p : A × Field 2 => X p.1 p.2))
    (hY : Measurable (fun p : A × Field 2 => Y p.1 p.2))
    (hx : ∀ a, Realizes μ x r C (X a)) (hy : ∀ a, Realizes μ x s D (Y a)) :
    Integrable (fun a => ∫ ω, |X a ω - Y a ω| ∂μ.toMeasure) P := by
  have hm := (hX.sub hY).abs.stronglyMeasurable.integral_prod_right' (ν := μ.toMeasure)
  refine (integrable_const ((1+C^2) + (1+D^2))).mono_nonneg hm.aestronglyMeasurable
    (Eventually.of_forall fun a => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards with a
  have hu := (hx a).memLp.integrable (by norm_num)
  have hv := (hy a).memLp.integrable (by norm_num)
  refine (integral_mono (hu.sub hv).abs (hu.abs.add hv.abs) (fun ω => abs_sub _ _)).trans ?_
  rw [integral_add' hu.abs hv.abs]
  exact add_le_add (abs_mean_le (hx a)) (abs_mean_le (hy a))

variable {I J : Type} [Fintype I] [Fintype J]
    {T : A → Table I} {U : A → Table J} {x : Point 2} {r s c B L M H K E : ℝ}
    {w : A → Weight I} {v : A → Weight J}

theorem plan_square (hm : RegularLaw μ)
    (hT : ValidPlan μ T x r c B M K w) (hU : ValidPlan μ U x s c B L H v)
    (hx : ∀ a, Fourth μ.toMeasure ((T a).rootRead μ M (w a)) C)
    (hy : ∀ a, Fourth μ.toMeasure ((U a).rootRead μ L (v a)) D)
    (he : (∫ a, ∫ ω, |(T a).rootRead μ M (w a) ω - (U a).rootRead μ L (v a) ω|
      ∂μ.toMeasure ∂P) ≤ E) (hR : 0 < R) (t : ℝ) :
    ‖plan μ P T M t w - plan μ P U L t v‖^2 ≤
      t^2 * (R*E + R⁻¹^2 * (8*(C+D))) := by
  let F := fun a => reading μ (T a) M (w a)
  let G := fun a => reading μ (U a) L (v a)
  have hb (a : A) : ‖F a - G a‖ ≤
      2*layerCost I c B M K + 2*layerCost J c B L H :=
    (norm_sub_le _ _).trans (add_le_add
      ((center_norm _).trans (hT.realizes hm a).properties.2.2)
      ((center_norm _).trans (hU.realizes hm a).properties.2.2))
  have hfg : StronglyMeasurable (fun a => F a - G a) :=
    (hT.strong hm).sub (hU.strong hm)
  have hf : Integrable (fun a => ‖F a-G a‖^2) P :=
    (MemLp.of_bound hfg.norm.aestronglyMeasurable _ (Eventually.of_forall fun a =>
      (Real.norm_of_nonneg (norm_nonneg _)).le.trans (hb a))).integrable_sq
  have hi := mean_abs_integrable (P := P)
    (hT.measurable.rootRead hT.weights μ) (hU.measurable.rootRead hU.weights μ)
    (hT.realizes hm) (hU.realizes hm)
  unfold plan
  rw [← smul_sub,← integral_sub (hT.average_bound hm P).1 (hU.average_bound hm P).1,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  refine mul_le_mul_of_nonneg_left ((square_average hfg hb).trans ?_) (sq_nonneg _)
  have hu := hi.const_mul R
  have hv := integrable_const (μ := P) (R⁻¹^2 * (8*(C+D)))
  refine (integral_mono hf (hu.add hv) (fun a => interpolate
    (hT.realizes hm a).memLp (hU.realizes hm a).memLp (hx a) (hy a) hR)).trans ?_
  rw [integral_add' hu hv,integral_const_mul,integral_const,probReal_univ,one_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left he hR.le) le_rfl

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
