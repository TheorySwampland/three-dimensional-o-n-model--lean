module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Exponential
import Mathlib.Tactic.Linarith

/-! The stable bound is stated for complex magnetic moments. Convert
it to a uniform bound on real source weights in the cluster's units,
using the norm of the corresponding first-component vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical MeasureTheory Real
open Stress.Fixed.Construction
open scoped ComplexConjugate InnerProductSpace

variable {μ : FieldLaw 2} {c Δ : ℝ} (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun x => c • x))

include hm

theorem complex_variance (q : RealTest) :
    (Collision.moment (μ.map fun x => c • x) [q] [q]).re = 2 * ‖valued hu q‖^2 := by
  let Q := μ.map fun x => c • x
  have h₀ := hu 0 0 q q
  have h₁ := hu 1 1 q q
  simp only [ite_true] at h₀ h₁
  have hi : Integrable (fun ω => magnetic ω q * starRingEnd ℂ (magnetic ω q)) Q.toMeasure := by
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
      Collision.integrable_word hm.products [q] [q]
  have hparts (ω : Field 2) : (magnetic ω q * starRingEnd ℂ (magnetic ω q)).re =
      ω (componentTest 0 q) * ω (componentTest 0 q) +
        ω (componentTest 1 q) * ω (componentTest 1 q) := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_apply]
    simp [magnetic, Complex.mul_re, Complex.mul_im]
  rw [Collision.moment_singleton,← real_inner_self_eq_norm_sq,valued_inner]
  refine (integral_re hi).symm.trans ?_
  change (∫ ω, (magnetic ω q * starRingEnd ℂ (magnetic ω q)).re ∂Q.toMeasure) = _
  simp only [hparts]
  refine (integral_add h₀.2.1 h₁.2.1).trans ?_
  rw [h₀.2.2,h₁.2.2,two_mul]
  rfl

theorem window_gaussian {q : RealTest} (hq : Collision.Window q) {B : ℝ}
    (hb : 2 * ‖valued hu q‖^2 ≤ B) :
    let X := valued hu q
    let a := Signal.rate B
    Integrable (fun ω => exp (a * (X ω)^2)) μ.toMeasure ∧
      (∫ ω, exp (a * (X ω)^2) ∂μ.toMeasure) ≤ max 2 B := by
  have he := Stress.Shear.Net.Law.controlled_window hm hq
    ((by positivity : 0 ≤ 2*‖valued hu q‖^2).trans hb)
    ((complex_variance hu hm q).trans_le hb) 0
  have hf : (fun ω => exp (Signal.rate B * (valued hu q ω)^2)) =ᵐ[μ.toMeasure]
      fun ω => exp (Signal.rate B * ((c • ω) (componentTest 0 q))^2) := by
    filter_upwards [valued_ae hu q] with ω h
    rw [h]
  refine ⟨((scale_law μ c).integrable_comp_of_integrable he.integrable_exp).congr hf.symm,?_⟩
  refine (integral_congr_ae hf).trans_le ?_
  have hi := he.integrable_exp
  have hl := he.exp
  rw [ProbabilityMeasure.toMeasure_map] at hi hl
  erw [integral_map (scale_law μ c).measurable.aemeasurable hi.aestronglyMeasurable] at hl
  exact hl

theorem window_exponential {q : RealTest} (hq : Collision.Window q) {B : ℝ}
    (hb : 2 * ‖valued hu q‖^2 ≤ B) (t : ℝ) :
    let f := fun ω => exp (t * valued hu q ω)
    ∃ u : Lp ℝ 2 μ.toMeasure, ⇑u =ᵐ[μ.toMeasure] f ∧
      ‖u‖ ≤ sqrt (max 2 B * exp (t^2/Signal.rate B)) := by
  let f := fun ω => exp (t * valued hu q ω)
  let a := Signal.rate B
  have ha : 0 < a := Signal.rate_pos B
  have hm' := (Lp.stronglyMeasurable (valued hu q)).measurable
  obtain ⟨hi,he⟩ := window_gaussian hu hm hq hb
  have hc : ∀ ω, f ω ^ 2 ≤ exp (a * (valued hu q ω)^2) * exp (t^2/a) := by
    intro ω
    unfold f
    rw [sq,← exp_add,← exp_add,exp_le_exp]
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [mul_add a (a * _),mul_div_cancel₀ _ ha.ne']
    nlinarith only [sq_nonneg (a * valued hu q ω - t)]
  have hi' : Integrable (fun ω => f ω ^ 2) μ.toMeasure := by
    refine (hi.mul_const (exp (t^2/a))).mono' (by unfold f; fun_prop) (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hc ω
  have h2 : MemLp f 2 μ.toMeasure :=
    (memLp_two_iff_integrable_sq (by unfold f; fun_prop)).mpr hi'
  refine ⟨h2.toLp _,h2.coeFn_toLp,le_sqrt_of_sq_le ?_⟩
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (exp_pos (t^2/a)).le)
  rw [← integral_mul_const]
  refine integral_mono_ae (L2.integrable_inner _ _) (hi.mul_const _) ?_
  filter_upwards [h2.coeFn_toLp] with ω hw
  rw [Real.inner_apply,hw,← sq]
  exact hc ω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
