module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Discard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover the complete first variation after subtracting one common endpoint plateau. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

open Motion
open Diagonal (price)
open Equator.Quiet.Sphere (chord)
open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos

open Insertion (plateau plateau_first plateau_second plateau_smooth regularPart)

variable {z : Point 2} {C ε : ℝ} {f : Point 2 → ℝ} {L : Reading}

private theorem Control.product (h : Control z C L) (hm : Measurable (body z L))
    (hf : Vanishes z f) :
    Integrable (fun q => f q * body z L q) ∧
    |∫ q, f q * body z L q| ≤ ∫ q, |f q| * price C z q := by
  have hb : ∀ᵐ q ∂volume, ‖f q * body z L q‖ ≤ |f q| * price C z q := by
    filter_upwards [h.selects.1] with q hq
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  refine ⟨(lower_cost hf C).mono' (hf.1.1.continuous.measurable.mul hm).aestronglyMeasurable hb,?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (lower_cost hf C) hb

theorem Control.integral (h : Control z C L) (hm : Measurable (body z L))
    (hf : Vanishes z f) : L f = ∫ q, f q * body z L q := by
  have ht := (discard hf h.nonneg).const_mul 2
  rw [mul_zero] at ht
  refine sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto ht ?_))
  filter_upwards [self_mem_nhdsWithin] with t ht'
  let g := damp z * quotient z f t
  have hg : Vanishes z g := damped z (quotient_test hf.1 ht' z)
  have he : L g = ∫ q, g q * body z L q := h.selects.2 _ (quotient_test hf.1 ht' z)
  have hb := h.dominated (hf.sub hg)
  rw [h.sub hf.1 hg.1] at hb
  have hr := (h.product hm (hf.sub hg)).2
  simp only [Pi.sub_apply,sub_mul] at hr
  rw [integral_sub (h.product hm hf).1 (h.product hm hg).1,← he] at hr
  refine (abs_sub_le _ (L g) _).trans ?_
  rw [abs_sub_comm (L g),two_mul]
  exact add_le_add hb hr

theorem test_plateau (ε : ℝ) : SmoothTest (plateau ε) := by
  refine ⟨plateau_smooth _,1,fun q => ?_⟩
  rw [plateau,abs_of_nonneg (Cap.outside_mem _ _).1]
  exact (Cap.outside_mem _ _).2

theorem Control.resolve (h : Control z C L) (hm : Measurable (body z L))
    (hε : 0 < ε) (hz : ε ≤ chord 0 z) (hf : SmoothTest f) (h₀ : f 0 = 0) :
    L f = f z * L (plateau ε) + ∫ q, regularPart ε f z (body z L) q := by
  have hp := test_plateau ε
  have hv : Vanishes z (f - f z • plateau ε) := by
    refine ⟨hf.sub (hp.mul _),?_,?_⟩
    · simp [h₀,plateau_first hε]
    · simp [plateau_second hε ((half_le_self hε.le).trans hz)]
  have he := h.integral hm hv
  rw [h.sub hf (hp.mul _),h.smul hp] at he
  exact (sub_eq_iff_eq_add'.mp he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation
end
