module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Weak
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Transfer the polynomial approximation in the compact spectral
coordinate to all variable-temperature realizations. Both measures
and reference normalizations may vary with the underlying law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory Set
open Equator.Rigid (axialSpectrum)
open Equator.Rigid.Cubic (discount mode evaluate coordinate coordinate_mem discount_pos)
open scoped Polynomial

variable {S : LatticeFamily} {μ : FieldLaw 2} {η c C : ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc₀ : 0 < c) (hC : 0 < C)

include hS hg hη hc₀ hC

theorem integrable_discount (hμ : μ ∈ family S) :
    Integrable discount (axialSpectrum μ) := by
  rw [← show mode 0 = discount from by funext x; simp [mode]]
  exact (continuous_mode hS hg hη hc₀ hC 0).1 μ hμ

theorem continuous_discount :
    ContinuousOn (fun P => ∫ x, discount x ∂axialSpectrum P) (family S) := by
  simpa only [mode, Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] using!
    (continuous_mode hS hg hη hc₀ hC 0).2

theorem integrable_test (hμ : μ ∈ family S) {g : ℝ → ℝ}
    (hc : ContinuousOn g (Icc (0 : ℝ) 1)) :
    Integrable (fun x => discount x * g (coordinate x)) (axialSpectrum μ) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc.norm
  have hm : Continuous (fun x => g (coordinate x)) :=
    hc.comp_continuous (by unfold coordinate; fun_prop) coordinate_mem
  refine ((integrable_discount hS hg hη hc₀ hC hμ).mul_const B).mono'
    ((show Measurable discount by unfold discount; fun_prop).mul hm.measurable).aestronglyMeasurable ?_
  filter_upwards [(physical hS hg hη hc₀ hC hμ).energy] with x hx
  rw [norm_mul, Real.norm_of_nonneg (discount_pos hx).le]
  exact mul_le_mul_of_nonneg_left (hB (mem_image_of_mem _ (coordinate_mem x))) (discount_pos hx).le

private theorem polynomial (q : ℝ[X]) :
    ContinuousOn (evaluate (fun x => q.eval x)) (family S) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    refine (hq.add hr).congr fun μ hμ => ?_
    have h₁ := integrable_test hS hg hη hc₀ hC hμ (q.continuous.continuousOn (s := Icc 0 1))
    have h₂ := integrable_test hS hg hη hc₀ hC hμ (r.continuous.continuousOn (s := Icc 0 1))
    simp only [evaluate, Pi.add_apply, Polynomial.eval_add, mul_add, integral_add h₁ h₂]
  | monomial n a =>
    refine ((continuous_mode hS hg hη hc₀ hC n).2.const_mul a).congr fun μ hμ => ?_
    dsimp only [evaluate]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(physical hS hg hη hc₀ hC hμ).energy] with x hx
    simp only [Polynomial.eval_monomial, coordinate, mode, max_eq_left hx,
      ← Real.exp_natCast_mul, mul_neg]
    ring

theorem continuous_evaluate {g : ℝ → ℝ} (hc : ContinuousOn g (Icc (0 : ℝ) 1)) :
    ContinuousOn (evaluate g) (family S) := by
  obtain ⟨B, hB⟩ := (hg.compact_family hη hc₀ hS).bddAbove_image
    (continuous_discount hS hg hη hc₀ hC)
  apply continuousOn_of_uniform_approx_of_continuousOn
  intro u hu
  obtain ⟨ε, hε, he⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  let δ := ε / (|B| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 g hc δ hd
  refine ⟨_, polynomial hS hg hη hc₀ hC q, ?_⟩
  intro P hP
  apply he
  change dist (evaluate g P) (evaluate (fun z => q.eval z) P) < ε
  rw [dist_comm, dist_eq_norm, evaluate, evaluate, ← integral_sub
    (integrable_test hS hg hη hc₀ hC hP q.continuous.continuousOn)
    (integrable_test hS hg hη hc₀ hC hP hc)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le
    ((integrable_discount hS hg hη hc₀ hC hP).mul_const δ) ?_) ?_
  · filter_upwards [(physical hS hg hη hc₀ hC hP).energy] with x hx
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (discount_pos hx).le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hq _ (coordinate_mem x)).le (discount_pos hx).le
  · rw [integral_mul_const]
    have hh : (∫ x, discount x ∂axialSpectrum P) ≤ B := hB (mem_image_of_mem _ hP)
    refine (mul_lt_mul_of_pos_right (hh.trans_lt (lt_add_of_le_of_pos (le_abs_self _) one_pos))
      hd).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity : |B| + 1 ≠ 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
