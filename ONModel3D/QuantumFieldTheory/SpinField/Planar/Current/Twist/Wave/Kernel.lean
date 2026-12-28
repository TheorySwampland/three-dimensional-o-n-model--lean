module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave.Distance

/-! The truncated time weight is bounded at fixed period. The real
positive-field limit can therefore be taken without any uniform
finite-volume estimate at the target exponential rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave

open Filter StatisticalMechanics Susceptibility NonGaussian Threshold
open PhaseDiagram.Threshold (Cube Side project)
open Stiffness.Slab (torusKernel fieldKernel)
open scoped Topology

def contact (q : ℕ) (h μ : ℝ) (L : Side) (z : Cube L) : ℝ :=
  weight q μ (Kernel.lift z) * torusKernel (N := 2) 0 1 betaChi h (project L) z

def row (q : ℕ) (h μ : ℝ) (L : Side) : ℝ := ∑ z, contact q h μ L z

def limit (q : ℕ) (h μ : ℝ) : ℝ :=
  ∑' x, weight q μ x * fieldKernel (N := 2) betaChi 0 1 h x

theorem contact_nonneg (q : ℕ) (h μ : ℝ) {L : Side} (z : Cube L) :
    0 ≤ contact q h μ L z :=
  mul_nonneg (weight_nonneg _ _ _) (Kernel.torus_nonneg Ray.axes betaChi_pos.le z)

theorem row_nonneg (q : ℕ) (h μ : ℝ) (L : Side) : 0 ≤ row q h μ L :=
  Finset.sum_nonneg fun z _ => contact_nonneg q h μ z

theorem row_limit (q : ℕ) {h : ℝ} (hh : 0 < h) (μ : ℝ) :
    Summable (fun x => weight q μ x * fieldKernel (N := 2) betaChi 0 1 h x) ∧
      Tendsto (row q h μ) atTop (𝓝 (limit q h μ)) :=
  Kernel.weighted_limit (by decide) Ray.axes betaChi_pos hh (w := weight q μ)
    (C := Real.cosh (μ * q)) (d := 0)
    (by simpa only [pow_zero,mul_one] using weight_cap q μ)

theorem limit_le (q : ℕ) {h μ : ℝ} (hh : 0 < h) (hs : Summable (timeCost h μ)) :
    limit q h μ ≤ ∑' x, timeCost h μ x := by
  refine (row_limit q hh μ).1.tsum_le_tsum (fun x => ?_) hs
  rw [timeCost,mul_comm]
  exact mul_le_mul_of_nonneg_left (weight_upper _ _ _)
    (Kernel.nonneg (by decide) Ray.axes betaChi_pos hh x)

theorem convolution_le (q : ℕ) (h μ : ℝ) {L : Side} (w : Cube L → ℝ) :
    (∑ x, ∑ y, w x * w y * contact q h μ L (y-x)) ≤
      (∑ x, w x ^ 2) * row q h μ L := by
  let F := contact q h μ L
  have h₁ : (∑ x, ∑ y, w x ^ 2 * F (y-x)) = (∑ x, w x ^ 2) * row q h μ L := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    exact congrArg (w x ^ 2 * ·) (Equiv.sum_comp (Equiv.subRight x) F)
  have h₂ : (∑ x, ∑ y, w y ^ 2 * F (y-x)) = (∑ x, w x ^ 2) * row q h μ L := by
    rw [Finset.sum_comm,Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.mul_sum]
    exact congrArg (w y ^ 2 * ·) (Equiv.sum_comp (Equiv.subLeft y) F)
  refine le_trans (b := (∑ x, ∑ y, (w x ^ 2 * F (y-x) + w y ^ 2 * F (y-x))) / 2) ?_ ?_
  · rw [le_div_iff₀' zero_lt_two,Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (w x - w y)])
      (contact_nonneg q h μ _)
  · simp only [Finset.sum_add_distrib,h₁,h₂]
    exact le_of_eq (add_self_div_two _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Wave
end
