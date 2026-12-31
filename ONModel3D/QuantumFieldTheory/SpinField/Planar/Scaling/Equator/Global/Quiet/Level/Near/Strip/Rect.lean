module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Strip.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Flat
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A separable envelope on the plane has finite energy when
the kernel order splits between the two coordinate powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Strip

open Critical MeasureTheory Set Real Filter
open Critical.Rotation (Plane)
open scoped ENNReal

variable {a b r s u v : ℝ}

theorem coordinates : MeasurePreserving (fun p : Plane => (p 0,p 1))
    volume (volume.prod volume) :=
  (measurePreserving_finTwoArrow volume).comp (PiLp.volume_preserving_ofLp (Fin 2))

theorem ae_coordinate (p : Plane) : ∀ᵐ q : Plane, p 0 ≠ q 0 ∧ p 1 ≠ q 1 := by
  change ∀ᵐ q : Plane, (fun z : ℝ × ℝ => p 0 ≠ z.1 ∧ p 1 ≠ z.2) (q 0,q 1)
  refine coordinates.quasiMeasurePreserving.ae (p := fun z => p 0 ≠ z.1 ∧ p 1 ≠ z.2) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (p 0)),
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (p 1))]
    with q hq hq' using ⟨Ne.symm hq,Ne.symm hq'⟩

theorem lintegral_rect {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ p : Plane, f (p 0) * g (p 1)) = (∫⁻ x, f x) * ∫⁻ y, g y :=
  (coordinates.lintegral_comp (hf.comp measurable_fst |>.mul (hg.comp measurable_snd))).trans
    (lintegral_prod_mul hf.aemeasurable hg.aemeasurable)

theorem pair_finite {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f) (hgi : Integrable g) :
    (∫⁻ p : Plane, ∫⁻ q : Plane, ‖f (p 0,q 0)‖ₑ * ‖g (p 1,q 1)‖ₑ) < ∞ := by
  have h (p : Plane) : (∫⁻ q : Plane, ‖f (p 0,q 0)‖ₑ * ‖g (p 1,q 1)‖ₑ) =
      (∫⁻ x, ‖f (p 0,x)‖ₑ) * ∫⁻ y, ‖g (p 1,y)‖ₑ :=
    lintegral_rect (f := fun x => ‖f (p 0,x)‖ₑ) (g := fun y => ‖g (p 1,y)‖ₑ) (by fun_prop)
      (by fun_prop)
  simp_rw [h]
  rw [lintegral_rect hf.eNorm.lintegral_prod_right' hg.eNorm.lintegral_prod_right',
    ← lintegral_prod _ hf.eNorm.aemeasurable,← lintegral_prod _ hg.eNorm.aemeasurable]
  exact ENNReal.mul_lt_top hfi.hasFiniteIntegral hgi.hasFiniteIntegral

def rect (r s u v : ℝ) (p : Plane) := profile r s (p 0) * profile u v (p 1)

theorem rect_nonneg (r s u v : ℝ) (p : Plane) : 0 ≤ rect r s u v p :=
  mul_nonneg (profile_nonneg ..) (profile_nonneg ..)

@[fun_prop]
theorem measurable_rect (r s u v : ℝ) : Measurable (rect r s u v) := by
  unfold rect
  fun_prop

theorem integrable_rect (hr : r < 1) (hs : 1 < r+s) (hu : u < 1) (hv : 1 < u+v) :
    Integrable (rect r s u v) :=
  coordinates.integrable_comp_of_integrable
    ((integrable_profile hr hs).mul_prod (integrable_profile hu hv))

theorem split_kernel (ha : 0 < a) (hb : 0 < b) {p q : Plane}
    (h : p 0 ≠ q 0 ∧ p 1 ≠ q 1) :
    ‖p-q‖ₑ ^ (-(a+b)) ≤ ‖|p 0-q 0| ^ (-a)‖ₑ * ‖|p 1-q 1| ^ (-b)‖ₑ := by
  have hn : 0 < ‖p-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun he => h.1 (he ▸ rfl))
  rw [← ofReal_norm,ENNReal.ofReal_rpow_of_pos hn,
    Real.eNorm_of_nonneg (by positivity : 0 ≤ |p 0-q 0| ^ (-a)),
    Real.eNorm_of_nonneg (by positivity : 0 ≤ |p 1-q 1| ^ (-b)),
    ← ENNReal.ofReal_mul (by positivity),neg_add,rpow_add hn]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul
    (rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr h.1)) (PiLp.norm_apply_le (p-q) 0)
      (neg_nonpos.mpr ha.le))
    (rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr h.2)) (PiLp.norm_apply_le (p-q) 1)
      (neg_nonpos.mpr hb.le)) (by positivity) (by positivity))

theorem flat_rect (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hr : r+a/2 < 1) (hs : 1 < r+a/2+s) (hu : u+b/2 < 1) (hv : 1 < u+b/2+v) :
    flat (a+b) (rect r s u v) < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono fun p => lintegral_mono_ae ?_)
    (pair_finite (measurable_pair ..) (measurable_pair ..) (integrable_pair ha hr hs)
      (integrable_pair hb hu hv))
  filter_upwards [ae_coordinate p] with q hq
  refine (mul_le_mul_left (split_kernel ha.1 hb.1 hq) _).trans_eq ?_
  simp only [pair,rect,eNorm_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Strip
end
