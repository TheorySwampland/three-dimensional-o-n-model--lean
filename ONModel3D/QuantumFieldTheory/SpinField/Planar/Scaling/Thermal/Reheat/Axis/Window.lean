module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Smooth
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Logarithmic test windows on the moving energy spectrum. At
each time a full right half-line of translates is dominated by
one transported discount, also for the differentiated windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory Set
open Equator.Rigid (axialSpectrum square Spectrum Decays SmoothWindow)
open Equator.Rigid.Cubic (discount)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C : ℝ} {w : ℝ → ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C)

private theorem discount_anti {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    discount y ≤ discount x := by
  unfold discount
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (div_nonneg zero_le_one (add_nonneg zero_le_one (hx.trans hy)))
    (one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl hy)) 3)
    (Real.Gamma_pos_of_pos (by norm_num)).le

include hS hg hη hc hC

theorem initial (hw : Decays w) :
    ContinuousOn (fun P => square (axialSpectrum P) w 0) (family S) := by
  obtain ⟨g,ht,he⟩ := hw
  refine (continuous_evaluate hS hg hη hc hC ht).congr fun P hP => ?_
  apply integral_congr_ae
  filter_upwards [(energy hS hg hη hc hC hP).2] with x hx
  simp only [zero_add,he x hx]

theorem discount_at (hP : P ∈ family S) (s : ℝ) :
    Integrable (fun x => discount (Real.exp s * x)) (axialSpectrum P) := by
  have hm : Measurable (fun x : ℝ => Real.exp s * x) := by fun_prop
  have hv : Measurable discount := by unfold discount; fun_prop
  apply (integrable_map_measure (g := discount) hv.aestronglyMeasurable hm.aemeasurable).mp
  rw [transported hS hg hη hc hC hP]
  exact (integrable_discount hS hg hη hc hC (hg.action_mem hη hc hC hS hP _)).smul_measure
    ENNReal.ofReal_ne_top

theorem dominate (hw : Decays w) (hP : P ∈ family S) (a : ℝ) :
    ∃ b : ℝ → ℝ, Integrable b (axialSpectrum P) ∧
      ∀ᵐ x ∂axialSpectrum P, ∀ t ∈ Ici a, ‖w (t + Real.log x)‖ ≤ b x := by
  obtain ⟨B,hb,hu⟩ := hw.bound
  refine ⟨_,(discount_at hS hg hη hc hC hP a).const_mul B,?_⟩
  filter_upwards [(energy hS hg hη hc hC hP).2] with x hx
  intro t ht
  have he := hu (Real.exp t * x) (mul_pos (Real.exp_pos t) hx)
  rw [Real.log_mul (Real.exp_pos _).ne' hx.ne',Real.log_exp] at he
  exact he.trans (mul_le_mul_of_nonneg_left (discount_anti
    (mul_nonneg (Real.exp_pos a).le hx.le)
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) hx.le)) hb)

theorem integrable (hw : Decays w) (hP : P ∈ family S) (s : ℝ) :
    Integrable (fun x => w (s + Real.log x)) (axialSpectrum P) := by
  obtain ⟨_,hi,hh⟩ := dominate hS hg hη hc hC hw hP s
  exact hi.mono' (hw.continuous.measurable.comp
    (measurable_const.add Real.measurable_log)).aestronglyMeasurable
    (hh.mono fun _ h => h s le_rfl)

theorem differentiate (hw : Decays w) (hP : P ∈ family S) (hd : Differentiable ℝ w)
    (hd' : Decays (deriv w)) (s : ℝ) :
    HasDerivAt (square (axialSpectrum P) w) (square (axialSpectrum P) (deriv w) s) s := by
  obtain ⟨b,hi,hb⟩ := dominate hS hg hη hc hC hd' hP (s-1)
  have ht := integrable hS hg hη hc hC hw hP
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => w (t + Real.log x)) (F' := fun t x => deriv w (t + Real.log x))
    (Ici_mem_nhds (sub_lt_self s one_pos))
    (Eventually.of_forall fun t => (ht t).aestronglyMeasurable)
    (ht s) (integrable hS hg hη hc hC hd' hP s).aestronglyMeasurable hb hi ?_).2
  refine ae_of_all _ fun x t _ => ?_
  simpa only [mul_one] using! (hd (t + Real.log x)).hasDerivAt.comp t
    ((hasDerivAt_id' t).add_const (Real.log x))

theorem spectrum (hw : SmoothWindow w) (hP : P ∈ family S) : Spectrum (axialSpectrum P) w := by
  obtain ⟨hn,he⟩ := energy hS hg hη hc hC hP
  refine ⟨hn,he,(physical hS hg hη hc hC hP).damp,hw.positive,hw.smooth,
    integrable hS hg hη hc hC hw.test hP,continuous_iff_continuousAt.mpr fun s => ?_⟩
  exact (differentiate hS hg hη hc hC hw.test hP (hw.smooth.differentiable (by simp))
    hw.first s).continuousAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
