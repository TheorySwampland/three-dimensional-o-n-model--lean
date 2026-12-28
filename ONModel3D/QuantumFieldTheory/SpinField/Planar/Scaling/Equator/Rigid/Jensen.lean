module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Past
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The tangent line to the exponential gives the logarithmic mixture
inequality at a single jump. We keep the deficit of the contact atom.
It is strictly positive at every nonzero jump when the atom is present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open MeasureTheory Set Filter

variable {F : ℝ → ℝ} {c : ℝ} {ρ : Measure ℝ}

theorem shift_past (s v : ℝ) :
    MeasurePreserving (fun x => x + v) (volume.restrict (Iic s))
      (volume.restrict (Iic (s + v))) := by
  have h := (measurePreserving_add_right volume v).restrict_preimage
    (measurableSet_Iic (a := s + v))
  rwa [show (fun x => x + v) ⁻¹' Iic (s + v) = Iic s by ext; simp] at h

def excess (a : ℝ) := Real.exp (-a) - (-a + 1)

theorem excess_nonneg (a : ℝ) : 0 ≤ excess a := sub_nonneg.mpr (Real.add_one_le_exp _)

theorem excess_pos {a : ℝ} (ha : a ≠ 0) : 0 < excess a :=
  sub_pos.mpr (Real.add_one_lt_exp (neg_ne_zero.mpr ha))

def component (F : ℝ → ℝ) (x v : ℝ) := Real.exp (F x) * jump F x v

theorem component_le (F : ℝ → ℝ) (x v a : ℝ) :
    component F x v ≤ Real.exp (F (x + v)) * Real.exp (-a) +
      Real.exp (F x) * (a - 1) - Real.exp (F x) * deriv F x * v := by
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (F (x + v) - F x - a))
    (Real.exp_pos (F x)).le
  rw [← Real.exp_add, show F x + (F (x + v) - F x - a) = F (x + v) + -a by ring,
    Real.exp_add] at hh
  unfold component jump
  linarith only [hh]

namespace Density

theorem component_bound (h : Density F) :
    ∃ B : ℝ, ∀ x v, ‖component F x v‖ ≤ Real.exp (F x) * (B * v ^ 2) := by
  obtain ⟨B, hB, hb⟩ := h.smooth
  refine ⟨B, fun x v => ?_⟩
  rw [component, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (jump_bound h.diff hB hb x v) (Real.exp_pos _).le

theorem measurable_component (h : Density F) : Measurable (Function.uncurry (component F)) := by
  have hf := h.diff.continuous.measurable
  have hd := measurable_deriv F
  unfold Function.uncurry component jump
  fun_prop

theorem component_integrable (h : Density F) (s v : ℝ) :
    IntegrableOn (fun x => component F x v) (Iic s) := by
  obtain ⟨B, hb⟩ := h.component_bound
  exact ((h.past s).mul_const (B * v ^ 2)).mono'
    (h.measurable_component.comp (show Measurable (fun x : ℝ => (x, v)) by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun x => hb x v)

theorem joint (h : Density F) (hm : Moment ρ) (s : ℝ) :
    Integrable (Function.uncurry (component F)) ((volume.restrict (Iic s)).prod ρ) := by
  obtain ⟨B, hb⟩ := h.component_bound
  exact ((h.past s).mul_prod (hm.finite.const_mul B)).mono' h.measurable_component.aestronglyMeasurable
    (Eventually.of_forall fun x => hb x.1 x.2)

theorem jensen (h : Density F) (hc : 0 ≤ c) (s v : ℝ) :
    (∫ x in Iic s, component F x v) +
      c * excess (potential c F (s + v) - potential c F s) ≤
      total c F s * jump (potential c F) s v := by
  let a := potential c F (s + v) - potential c F s
  have hi : IntegrableOn (fun x => Real.exp (F (x + v))) (Iic s) :=
    (shift_past s v).integrable_comp_of_integrable (h.past _)
  have he : (∫ x in Iic s, Real.exp (F (x + v))) = ∫ x in Iic (s + v), Real.exp (F x) :=
    (shift_past s v).integral_comp (measurableEmbedding_addRight v) (fun x => Real.exp (F x))
  have hj := integral_mono (h.component_integrable s v)
    (((hi.mul_const (Real.exp (-a))).add ((h.past s).mul_const (a - 1))).sub
      ((h.slope_integrable s).mul_const v)) (fun x => component_le F x v a)
  rw [integral_sub' ((hi.mul_const _).add ((h.past s).mul_const _))
    ((h.slope_integrable s).mul_const _), integral_add' (hi.mul_const _)
    ((h.past s).mul_const _), integral_mul_const, integral_mul_const, integral_mul_const,
    h.slope, he] at hj
  have hx : total c F (s + v) * Real.exp (-a) = total c F s := by
    unfold a potential
    rw [neg_sub, Real.exp_sub, Real.exp_log (h.total_pos hc s), Real.exp_log (h.total_pos hc _),
      mul_div_cancel₀ _ (h.total_pos hc _).ne']
  rw [jump, (h.potential_deriv hc s).deriv, ← show a = potential c F (s + v) - potential c F s from rfl, mul_sub, ← mul_assoc,
    mul_comm (total c F s) v, mul_assoc, mul_div_cancel₀ _ (h.total_pos hc s).ne']
  change (∫ x in Iic s, component F x v) + c * excess a ≤ _
  unfold total at hx ⊢
  unfold excess
  linarith only [hj, hx]

end Density

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
