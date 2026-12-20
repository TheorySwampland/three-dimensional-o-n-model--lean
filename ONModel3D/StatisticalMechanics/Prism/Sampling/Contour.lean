module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Moving a vertical contour across a closed strip under quadratic
decay, as in ising-ii/prism/sampling.md, lines 39–51 and 89–93,
and prism/layer.md, lines 88–93 and 109. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open MeasureTheory Filter Complex
open scoped Topology

variable {a b C x : ℝ} {f : ℂ → ℂ}

theorem integrable_vertical
    (hf : ∀ z : ℂ, z.re ∈ Set.uIcc a b → DifferentiableAt ℂ f z)
    (hb : ∀ x ∈ Set.uIcc a b, ∀ y : ℝ, ‖f (x + y * I)‖ ≤ C / (1 + y^2))
    (hx : x ∈ Set.uIcc a b) :
    Integrable (fun y : ℝ => f (x + y * I)) := by
  have hc : Continuous (fun y : ℝ => f (x + y * I)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hl : Continuous (fun t : ℝ => (x : ℂ) + t * I) :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    exact (hf (x + y * I) (by simpa using hx)).continuousAt.comp
      (f := fun t : ℝ => (x : ℂ) + t * I) hl.continuousAt
  refine (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable ?_
  exact ae_of_all _ fun y => (hb x hx y).trans_eq (div_eq_mul_inv _ _)

theorem norm_integral_vertical_le
    (hb : ∀ x ∈ Set.uIcc a b, ∀ y : ℝ, ‖f (x + y * I)‖ ≤ C / (1 + y^2))
    (hx : x ∈ Set.uIcc a b) :
    ‖∫ y : ℝ, f (x + y * I)‖ ≤ C * Real.pi := by
  refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul C)
    (ae_of_all _ fun y => (hb x hx y).trans_eq (div_eq_mul_inv _ _))).trans_eq ?_
  rw [integral_const_mul, integral_univ_inv_one_add_sq]

private theorem horizontal_vanishes
    (hb : ∀ x ∈ Set.uIcc a b, ∀ y : ℝ, ‖f (x + y * I)‖ ≤ C / (1 + y^2))
    (u : ℝ → ℝ) (hu : ∀ r, (u r)^2 = r^2) :
    Tendsto (fun r : ℝ => ∫ x : ℝ in a..b, f (x + u r * I)) atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => 1 + r^2) atTop atTop :=
    tendsto_atTop_mono (fun r => le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hc : Tendsto (fun r : ℝ => C / (1 + r^2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  refine squeeze_zero_norm (fun r => ?_) (show Tendsto (fun r : ℝ => C / (1 + r^2) * |b - a|)
    atTop (𝓝 0) by simpa only [zero_mul] using hc.mul_const |b - a|)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  simpa only [hu] using hb x (Set.uIoc_subset_uIcc hx) (u r)

theorem vertical_shift
    (hf : ∀ z : ℂ, z.re ∈ Set.uIcc a b → DifferentiableAt ℂ f z)
    (hb : ∀ x ∈ Set.uIcc a b, ∀ y : ℝ, ‖f (x + y * I)‖ ≤ C / (1 + y^2)) :
    (∫ y : ℝ, f (a + y * I)) = ∫ y : ℝ, f (b + y * I) := by
  have hrect (r : ℝ) :
      (∫ x : ℝ in a..b, f (x + (-r : ℝ) * I)) - (∫ x : ℝ in a..b, f (x + r * I)) +
        I • (∫ y : ℝ in -r..r, f (b + y * I)) - I • (∫ y : ℝ in -r..r, f (a + y * I)) = 0 :=
    integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, -r⟩ ⟨b, r⟩
      (fun z hz => (hf z (mem_reProdIm.mp hz).1).differentiableWithinAt)
  have ha := intervalIntegral_tendsto_integral
    (integrable_vertical hf hb Set.left_mem_uIcc) tendsto_neg_atTop_atBot tendsto_id
  have hc := intervalIntegral_tendsto_integral
    (integrable_vertical hf hb Set.right_mem_uIcc) tendsto_neg_atTop_atBot tendsto_id
  have hl := horizontal_vanishes hb (fun r => -r) neg_sq
  have hu := horizontal_vanishes hb id (fun _ => rfl)
  have ht := ((hl.sub hu).add (hc.const_smul I)).sub (ha.const_smul I)
  simp only [id_eq, hrect, sub_self, zero_add] at ht
  have he := sub_eq_zero.mp (tendsto_nhds_unique ht tendsto_const_nhds)
  exact (mul_left_cancel₀ I_ne_zero he).symm

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
