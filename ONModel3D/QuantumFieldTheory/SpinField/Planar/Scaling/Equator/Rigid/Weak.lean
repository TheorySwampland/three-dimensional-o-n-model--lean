module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Cubic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weighted convergence of the positive spectra, by approximation on
the compact energy coordinate exp(-E). The same cubic bound works for
the window and its first two logarithmic derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Cubic

open Critical Collision Filter MeasureTheory NonGaussian Set
open scoped Polynomial

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2} {η : ℝ}

def coordinate (x : ℝ) := Real.exp (-max x 0)
def evaluate (g : ℝ → ℝ) (P : FieldLaw 2) :=
  ∫ x, discount x * g (coordinate x) ∂axialSpectrum P

theorem coordinate_mem (x : ℝ) : coordinate x ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

variable (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)

include hg hν hS hp

theorem integrable_discount (hμ : μ ∈ clusterLaws ν S p) :
    Integrable discount (axialSpectrum μ) := by
  rw [← show mode 0 = discount from by funext x; simp [mode]]
  exact (continuous_mode hg hν hS hp 0).1 μ hμ

theorem continuous_discount :
    ContinuousOn (fun P => ∫ x, discount x ∂axialSpectrum P) (clusterLaws ν S p) := by
  simpa only [mode, Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] using!
    (continuous_mode hg hν hS hp 0).2

theorem integrable_test (hμ : μ ∈ clusterLaws ν S p) {g : ℝ → ℝ}
    (hc : ContinuousOn g (Icc (0 : ℝ) 1)) :
    Integrable (fun x => discount x * g (coordinate x)) (axialSpectrum μ) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc.norm
  have hm : Continuous (fun x => g (coordinate x)) :=
    hc.comp_continuous (by unfold coordinate; fun_prop) coordinate_mem
  refine ((integrable_discount hg hν hS hp hμ).mul_const B).mono'
    ((show Measurable discount by unfold discount; fun_prop).mul hm.measurable).aestronglyMeasurable ?_
  filter_upwards [(physical hν hS hp hμ).energy] with x hx
  rw [norm_mul, Real.norm_of_nonneg (discount_pos hx).le]
  exact mul_le_mul_of_nonneg_left (hB (mem_image_of_mem _ (coordinate_mem x))) (discount_pos hx).le

private theorem polynomial (q : ℝ[X]) :
    ContinuousOn (evaluate (fun x => q.eval x)) (clusterLaws ν S p) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    refine (hq.add hr).congr fun μ hμ => ?_
    have h₁ := integrable_test hg hν hS hp hμ (q.continuous.continuousOn (s := Icc 0 1))
    have h₂ := integrable_test hg hν hS hp hμ (r.continuous.continuousOn (s := Icc 0 1))
    simp only [evaluate, Pi.add_apply, Polynomial.eval_add, mul_add, integral_add h₁ h₂]
  | monomial n a =>
    refine ((continuous_mode hg hν hS hp n).2.const_mul a).congr fun μ hμ => ?_
    dsimp only [evaluate]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(physical hν hS hp hμ).energy] with x hx
    simp only [Polynomial.eval_monomial, coordinate, mode, max_eq_left hx,
      ← Real.exp_natCast_mul, mul_neg]
    ring

theorem continuous_evaluate {g : ℝ → ℝ} (hc : ContinuousOn g (Icc (0 : ℝ) 1)) :
    ContinuousOn (evaluate g) (clusterLaws ν S p) := by
  obtain ⟨B, hB⟩ := (clusterLaws_compact hν hS hp).bddAbove_image
    (continuous_discount hg hν hS hp)
  apply continuousOn_of_uniform_approx_of_continuousOn
  intro u hu
  obtain ⟨ε, hε, he⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  let δ := ε / (|B| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 g hc δ hd
  refine ⟨_, polynomial hg hν hS hp q, ?_⟩
  intro P hP
  apply he
  change dist (evaluate g P) (evaluate (fun z => q.eval z) P) < ε
  rw [dist_comm, dist_eq_norm, evaluate, evaluate, ← integral_sub
    (integrable_test hg hν hS hp hP q.continuous.continuousOn)
    (integrable_test hg hν hS hp hP hc)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le
    ((integrable_discount hg hν hS hp hP).mul_const δ) ?_) ?_
  · filter_upwards [(physical hν hS hp hP).energy] with x hx
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (discount_pos hx).le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hq _ (coordinate_mem x)).le (discount_pos hx).le
  · rw [integral_mul_const]
    have hh : (∫ x, discount x ∂axialSpectrum P) ≤ B := hB (mem_image_of_mem _ hP)
    refine (mul_lt_mul_of_pos_right (hh.trans_lt (lt_add_of_le_of_pos (le_abs_self _) one_pos))
      hd).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity : |B| + 1 ≠ 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Cubic
end
