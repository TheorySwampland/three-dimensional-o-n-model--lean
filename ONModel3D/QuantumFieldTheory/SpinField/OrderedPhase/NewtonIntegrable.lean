module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! Absolute integrability of Newton pairings on three-dimensional
Schwartz space. Near the diagonal use the integrable inverse norm in
the difference variable. Away from the diagonal use the product of the
two integrable test norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open MeasureTheory QFTInfra.Foundation
open scoped InnerProductSpace
open Critical (RealTest)

private def nearInverse (x : Point 2) : ℝ :=
  (Metric.ball (0 : Point 2) 1).indicator (fun z => ‖z‖⁻¹) x

private theorem nearInverse_nonneg (x : Point 2) : 0 ≤ nearInverse x :=
  Set.indicator_nonneg (fun z _ => inv_nonneg.mpr (norm_nonneg z)) x

private theorem integrable_nearInverse : Integrable nearInverse := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  apply (integrable_indicator_iff measurableSet_ball).mpr
  apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) (by omega)
    (by rw [hd]; norm_num)
  · filter_upwards with x
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),one_mul,
      Real.rpow_neg (norm_nonneg _),Real.rpow_one]
  · exact (continuous_id.norm.measurable.inv).aestronglyMeasurable

private theorem inv_radius_le (x : Point 2) :
    (Real.sqrt (∑ i, x i ^ 2))⁻¹ ≤ 1 + nearInverse x := by
  have hr : ‖x‖ ≤ Real.sqrt (∑ i, x i ^ 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  by_cases hx : x = 0
  · subst x
    simpa using add_nonneg zero_le_one (nearInverse_nonneg 0)
  refine (inv_anti₀ (norm_pos_iff.mpr hx) hr).trans ?_
  by_cases hb : x ∈ Metric.ball (0 : Point 2) 1
  · rw [nearInverse,Set.indicator_of_mem hb]
    exact le_add_of_nonneg_left zero_le_one
  · rw [nearInverse,Set.indicator_of_notMem hb,add_zero]
    exact inv_le_one_of_one_le₀ (by simpa [Metric.mem_ball] using hb)

theorem integrable_newton_norm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : SchwartzMap (Point 2) E) (g : SchwartzMap (Point 2) F) :
    Integrable (fun p : Point 2 × Point 2 =>
      ‖f p.1‖ * ‖g p.2‖ / Real.sqrt (∑ i, (p.1 i - p.2 i)^2)) := by
  let M := SchwartzMap.seminorm ℝ 0 0 f
  have hf : Integrable (fun x => ‖f x‖) := f.integrable.norm
  have hg : Integrable (fun y => ‖g y‖) := g.integrable.norm
  have hnear : Integrable (fun p : Point 2 × Point 2 =>
      M * (nearInverse (p.1 - p.2) * ‖g p.2‖)) :=
    ((measurePreserving_sub_prod volume volume).integrable_comp_of_integrable
      (integrable_nearInverse.mul_prod hg)).const_mul M
  refine ((hf.mul_prod hg).add hnear).mono' ?_ ?_
  · have hc : Continuous (fun p : Point 2 × Point 2 => ‖f p.1‖ * ‖g p.2‖) :=
      (f.continuous.comp continuous_fst).norm.mul (g.continuous.comp continuous_snd).norm
    exact (hc.measurable.div (by fun_prop)).aestronglyMeasurable
  · filter_upwards with p
    rw [Real.norm_of_nonneg (by positivity),div_eq_mul_inv]
    calc
      _ ≤ ‖f p.1‖ * ‖g p.2‖ * (1 + nearInverse (p.1 - p.2)) :=
        mul_le_mul_of_nonneg_left (inv_radius_le (p.1 - p.2)) (by positivity)
      _ = ‖f p.1‖ * ‖g p.2‖ + ‖f p.1‖ * (nearInverse (p.1 - p.2) * ‖g p.2‖) := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (SchwartzMap.norm_le_seminorm ℝ f _) (mul_nonneg (nearInverse_nonneg _) (norm_nonneg _)))

theorem integrable_newton_product (f g : RealTest) :
    Integrable (fun p : Point 2 × Point 2 =>
      |f p.1 * g p.2| / Real.sqrt (∑ i, (p.1 i - p.2 i)^2)) := by
  simpa only [Real.norm_eq_abs,abs_mul] using integrable_newton_norm f g

theorem integrable_transverseKernel {N : ℕ+} (e : Spin N) (f g : SpinTest N) :
    Integrable (transverseKernel e f g) := by
  have h := integrable_newton_norm (transverseTest e f) (transverseTest e g)
  refine (h.div_const (4 * Real.pi)).mono' ?_ ?_
  · have hm : Measurable (transverseKernel e f g) := by
      unfold transverseKernel
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards with p
    have hc : 0 ≤ 4 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
    rw [transverseKernel_eq,norm_div,Real.norm_of_nonneg (mul_nonneg hc (Real.sqrt_nonneg _)),
      div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (norm_inner_le_norm _ _) (Real.sqrt_nonneg _)) hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
