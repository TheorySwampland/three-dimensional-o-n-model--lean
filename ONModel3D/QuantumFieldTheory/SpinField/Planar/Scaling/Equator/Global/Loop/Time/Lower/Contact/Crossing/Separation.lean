module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single bounded holomorphic interpolant follows from finite complex linear tests. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing

open scoped ComplexConjugate Pointwise
open Complex Metric Set

private def align (a : ℂ) : ℂ := conj a / (‖a‖ : ℂ)

private theorem align_norm (a : ℂ) : ‖align a‖ ≤ 1 := by
  rw [align, Complex.norm_div, norm_conj, Complex.norm_of_nonneg (norm_nonneg a)]
  exact div_self_le_one _

private theorem align_mul (a : ℂ) : align a * a = (‖a‖ : ℂ) := by
  by_cases ha : a = 0
  · simp [ha, align]
  · have hn : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
    rw [align, div_mul_eq_mul_div₀, conj_mul', sq, mul_div_cancel_right₀ _ hn]

theorem approximate_of_tests {ι : Type*} [Fintype ι] {U : Set ℂ} {z v : ι → ℂ}
    {B ε : ℝ} (hB : 0 ≤ B) (he : 0 < ε)
    (h : ∀ ρ : ι → ℂ, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ (∀ w ∈ U, ‖f w‖ ≤ B) ∧
      ‖∑ j, ρ j * v j‖ ≤ ‖∑ j, ρ j * f (z j)‖ + ε * ∑ j, ‖ρ j‖) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ (∀ w ∈ U, ‖f w‖ ≤ B) ∧
      ∀ j, ‖f (z j) - v j‖ ≤ 2 * ε := by
  classical
  let C : Set (ι → ℂ) := {w | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧
    (∀ x ∈ U, ‖f x‖ ≤ B) ∧ (fun j => f (z j)) = w}
  let S : Set (ι → ℂ) := C + ball 0 (2 * ε)
  suffices hv : v ∈ S by
    obtain ⟨_, ⟨f, hf, hfb, rfl⟩, e, heb, rfl⟩ := hv
    refine ⟨f, hf, hfb, fun j => ?_⟩
    rw [mem_ball, dist_zero_right] at heb
    simp only [Pi.add_apply, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
    exact (norm_le_pi_norm e j).trans heb.le
  have hC : Convex ℝ C := by
    apply convex_iff_add_mem.mpr
    rintro _ ⟨f, hf, hfb, rfl⟩ _ ⟨g, hg, hgb, rfl⟩ a b ha hb hab
    refine ⟨fun x => a • f x + b • g x, (hf.const_smul a).add (hg.const_smul b), ?_, rfl⟩
    intro x hx
    calc
      ‖a • f x + b • g x‖ ≤ ‖a • f x‖ + ‖b • g x‖ := norm_add_le _ _
      _ ≤ a * B + b * B := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left (hfb x hx) ha)
          (mul_le_mul_of_nonneg_left (hgb x hx) hb)
      _ = B := by rw [← add_mul, hab, one_mul]
  by_contra hv
  have hS : Convex ℝ S := hC.add (convex_ball 0 _)
  have hSo : IsOpen S := isOpen_ball.add_left
  have hzero : (0 : ι → ℂ) ∈ S := by
    have hzeroC : (0 : ι → ℂ) ∈ C :=
      ⟨fun _ => 0, differentiableOn_const (0 : ℂ), fun _ _ => by simpa using hB, rfl⟩
    have hzeroB : (0 : ι → ℂ) ∈ ball 0 (2 * ε) := mem_ball_self (by linarith)
    simpa only [zero_add] using Set.add_mem_add hzeroC hzeroB
  obtain ⟨L, hLv, hLsep⟩ := RCLike.separate_convex_open_set (𝕜 := ℂ) hzero hS hSo hv
  let ρ : ι → ℂ := fun j => L (Pi.single j 1)
  have hL (w : ι → ℂ) : L w = ∑ j, ρ j * w j := by
    calc
      L w = L (∑ j, Pi.single j (w j)) := congrArg L (LinearMap.sum_single_apply (fun _ : ι => ℂ) w).symm
      _ = ∑ j, ρ j * w j := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hs : Pi.single j (w j) = w j • (Pi.single j (1 : ℂ) : ι → ℂ) := by
          rw [← Pi.single_smul', smul_eq_mul, mul_one]
        rw [hs, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨f, hf, hfb, htest⟩ := h ρ
  let a : ℂ := ∑ j, ρ j * f (z j)
  let w : ι → ℂ := fun j => align a * f (z j)
  have hw : w ∈ C := by
    refine ⟨fun x => align a * f x, hf.const_mul _, ?_, rfl⟩
    intro x hx
    rw [Complex.norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (align_norm a)).trans (hfb x hx)
  have hwL : (L w).re = ‖a‖ := by
    have hsum : (∑ j, ρ j * w j) = ∑ j, align a * (ρ j * f (z j)) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [w]
      ring
    rw [hL, hsum, ← Finset.mul_sum]
    change (align a * a).re = _
    rw [align_mul, Complex.ofReal_re]
  let e : ι → ℂ := fun j => (ε : ℂ) * align (ρ j)
  have heb : e ∈ ball 0 (2 * ε) := by
    rw [mem_ball, dist_zero_right, pi_norm_lt_iff (show 0 < 2 * ε by linarith)]
    intro j
    rw [show e j = (ε : ℂ) * align (ρ j) from rfl, Complex.norm_mul,
      Complex.norm_of_nonneg he.le]
    exact (mul_le_of_le_one_right he.le (align_norm (ρ j))).trans_lt (by linarith)
  have heL : (L e).re = ε * ∑ j, ‖ρ j‖ := by
    rw [hL, Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (ρ j * ((ε : ℂ) * align (ρ j))).re = _
    have heq : ρ j * ((ε : ℂ) * align (ρ j)) = (ε : ℂ) * (align (ρ j) * ρ j) := by ring
    rw [heq, align_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsep : (L (w + e)).re < (L v).re := by
    change (L v).re = 1 at hLv
    rw [hLv]
    exact hLsep _ (Set.add_mem_add hw heb)
  rw [map_add, Complex.add_re, hwL, heL, hL v] at hsep
  have hnorm : (∑ j, ρ j * v j).re ≤ ‖∑ j, ρ j * v j‖ := Complex.re_le_norm _
  exact (hsep.trans_le (hnorm.trans htest)).false

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing
end
