module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Weak
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! A test of the logarithmic energy with continuous weighted values
at zero and at infinity. The scale parameter is allowed to vary on an
entire half-line when dominating the derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Collision Filter MeasureTheory NonGaussian Set Orbit Rigid.Cubic
open Selection.Speed (spacing)
open scoped Topology

def Decays (w : ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) ∧
    ∀ x : ℝ, 0 < x → w (Real.log x) = discount x * g (coordinate x)

namespace Decays

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {η : ℝ} {w : ℝ → ℝ} (hw : Decays w)

include hw

theorem continuous : Continuous w := by
  obtain ⟨g, hc, he⟩ := hw
  have hh : Continuous (fun x => discount (Real.exp x)) := by
    unfold discount
    fun_prop (disch := intro x; positivity)
  have hu := hc.comp_continuous (show Continuous coordinate by unfold coordinate; fun_prop)
    coordinate_mem
  refine (hh.mul (hu.comp Real.continuous_exp)).congr fun x => ?_
  simpa only [Real.log_exp] using! (he (Real.exp x) (Real.exp_pos x)).symm

theorem bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 < x → ‖w (Real.log x)‖ ≤ B * discount x := by
  obtain ⟨g, hc, he⟩ := hw
  obtain ⟨A, ha⟩ := isCompact_Icc.bddAbove_image hc.norm
  refine ⟨|A|, abs_nonneg _, fun x hx => ?_⟩
  rw [he x hx, norm_mul, Real.norm_of_nonneg (discount_pos hx.le).le, mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((ha (mem_image_of_mem _ (coordinate_mem _))).trans (le_abs_self _)) (discount_pos hx.le).le

omit hw in
private theorem discount_anti {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : discount y ≤ discount x := by
  unfold discount
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (div_nonneg zero_le_one (add_nonneg zero_le_one (hx.trans hy)))
    (one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl hy)) 3)
    (Real.Gamma_pos_of_pos (by norm_num)).le

variable (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)

include hg hν hS hp

theorem continuous_initial :
    ContinuousOn (fun P => square (axialSpectrum P) w 0) (clusterLaws ν S p) := by
  obtain ⟨g, hc, he⟩ := hw
  refine (continuous_evaluate hg hν hS hp hc).congr fun P hP => ?_
  apply integral_congr_ae
  filter_upwards [((physical hν hS hp hP).strict (hg.strict hν hS hp hP)).2] with x hx
  simp only [zero_add, he x hx]

omit hw in
theorem integrable_discount_at (hμ : μ ∈ clusterLaws ν S p) (s : ℝ) :
    Integrable (fun x => discount (Real.exp s * x)) (axialSpectrum μ) := by
  have hm : Measurable (fun x : ℝ => Real.exp s * x) := by fun_prop
  have hv : Measurable discount := by unfold discount; fun_prop
  apply (integrable_map_measure (g := discount) hv.aestronglyMeasurable hm.aemeasurable).mp
  rw [measure_timeAct hν hS hp hμ]
  exact (integrable_discount hg hν hS hp (timeAct_mem hν hS hp hμ _)).smul_measure
    ENNReal.ofReal_ne_top

theorem dominate (hμ : μ ∈ clusterLaws ν S p) (a : ℝ) :
    ∃ b : ℝ → ℝ, Integrable b (axialSpectrum μ) ∧
      ∀ᵐ x ∂axialSpectrum μ, ∀ t ∈ Ici a, ‖w (t + Real.log x)‖ ≤ b x := by
  obtain ⟨B, hb, hu⟩ := hw.bound
  refine ⟨_, (integrable_discount_at hg hν hS hp hμ a).const_mul B, ?_⟩
  filter_upwards [((physical hν hS hp hμ).strict (hg.strict hν hS hp hμ)).2] with x hx
  intro t ht
  have he := hu (Real.exp t * x) (mul_pos (Real.exp_pos t) hx)
  rw [Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp] at he
  exact he.trans (mul_le_mul_of_nonneg_left (discount_anti
    (mul_nonneg (Real.exp_pos a).le hx.le)
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) hx.le)) hb)

theorem integrable (hμ : μ ∈ clusterLaws ν S p) (s : ℝ) :
    Integrable (fun x => w (s + Real.log x)) (axialSpectrum μ) := by
  obtain ⟨_, hi, hh⟩ := hw.dominate hg hν hS hp hμ s
  exact hi.mono' (hw.continuous.measurable.comp
    (measurable_const.add Real.measurable_log)).aestronglyMeasurable
    (hh.mono fun _ h => h s le_rfl)

theorem derivative (hμ : μ ∈ clusterLaws ν S p) (hd : Differentiable ℝ w)
    (hd' : Decays (deriv w)) (s : ℝ) :
    HasDerivAt (square (axialSpectrum μ) w) (square (axialSpectrum μ) (deriv w) s) s := by
  obtain ⟨b, hi, hb⟩ := hd'.dominate hg hν hS hp hμ (s - 1)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => w (t + Real.log x)) (F' := fun t x => deriv w (t + Real.log x))
    (Ici_mem_nhds (sub_lt_self s one_pos))
    (Eventually.of_forall fun t => (hw.integrable hg hν hS hp hμ t).aestronglyMeasurable)
    (hw.integrable hg hν hS hp hμ s) (hd'.integrable hg hν hS hp hμ s).aestronglyMeasurable
    hb hi ?_).2
  refine ae_of_all _ fun x t _ => ?_
  simpa only [mul_one] using! (hd (t + Real.log x)).hasDerivAt.comp t
    ((hasDerivAt_id' t).add_const (Real.log x))

end Decays
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
