module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Convex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The compensated increment of a trace window is the average of its
second derivative along a segment, with an explicit quadratic weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace

open Filter MeasureTheory Set
open scoped Topology

variable {F F₁ F₂ : ℝ → ℝ}

theorem remainder (h₀ : ∀ s, HasDerivAt F (F₁ s) s)
    (h₁ : ∀ s, HasDerivAt F₁ (F₂ s) s) (hc : Continuous F₂) (s v : ℝ) :
    v ^ 2 * (∫ u in (0 : ℝ)..1, (1 - u) * F₂ (s + u * v)) =
      F (s + v) - F s - v * F₁ s := by
  let G (u : ℝ) := F (s + u * v) + (1 - u) * v * F₁ (s + u * v)
  have hd (u : ℝ) : HasDerivAt G (v ^ 2 * ((1 - u) * F₂ (s + u * v))) u := by
    have hu : HasDerivAt (fun x => s + x * v) v u := by
      simpa using ((hasDerivAt_id' u).mul_const v).const_add s
    have hv := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).mul_const v
    convert ((h₀ _).comp u hu).add (hv.mul ((h₁ _).comp u hu)) using 1
    · rfl
    simp only [Function.comp_apply, Pi.sub_apply]
    ring
  have hi : Continuous (fun u : ℝ => v ^ 2 * ((1 - u) * F₂ (s + u * v))) := by
    fun_prop
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) (hi.intervalIntegrable _ _)]
  simp only [G, one_mul, sub_self, zero_mul, add_zero, sub_zero]
  ring

theorem average_deriv {κ : Measure ℝ} [IsFiniteMeasure κ] {B C : ℝ}
    (h : ∀ s, HasDerivAt F (F₁ s) s) (hc : Continuous F₁)
    (hb : ∀ x, ‖F x‖ ≤ B) (hd : ∀ x, ‖F₁ x‖ ≤ C) (s : ℝ) :
    HasDerivAt (average κ F) (average κ F₁ s) s := by
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  have hm (x : ℝ) : AEStronglyMeasurable (fun t => F (x + t)) κ :=
    (hf.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := κ)
    (F := fun x t => F (x + t)) (F' := fun x t => F₁ (x + t))
    (bound := fun _ => C) (univ_mem : univ ∈ 𝓝 s) (.of_forall hm)
    ((integrable_const B).mono' (hm s) (.of_forall fun t => hb (s + t)))
    (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (.of_forall fun t x _ => hd (x + t)) (integrable_const C) ?_).2
  refine .of_forall fun t x _ => ?_
  simpa only [Function.comp_def, mul_one] using (h _).comp x ((hasDerivAt_id' x).add_const t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace
end
