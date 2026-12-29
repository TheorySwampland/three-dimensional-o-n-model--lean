module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Gram
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! Scaling the disjoint columns gives a factor whose Gram matrix
has entries in the unit interval, including zero-weight labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {X I : Type} [Fintype X] [DecidableEq I] {m : X → ℝ} {r : ℝ}

theorem denominator_pos (hm : ∀ x, 0 ≤ m x) (hr : 0 < r) (a : X → I) (i : I) :
    0 < mass m a i + r :=
  add_pos_of_nonneg_of_pos (mass_nonneg hm a i) hr

theorem ratio_nonneg (hm : ∀ x, 0 ≤ m x) (hr : 0 < r) (a : X → I) (i : I) :
    0 ≤ mass m a i / (mass m a i + r) :=
  div_nonneg (mass_nonneg hm a i) (denominator_pos hm hr a i).le

theorem ratio_lt_one (hm : ∀ x, 0 ≤ m x) (hr : 0 < r) (a : X → I) (i : I) :
    mass m a i / (mass m a i + r) < 1 := by
  apply (div_lt_iff₀ (denominator_pos hm hr a i)).mpr
  rw [one_mul]
  exact lt_add_of_pos_right _ hr

variable [Fintype I]

private def scaled (m : X → ℝ) (a : X → I) (r : ℝ) : Matrix X I ℝ :=
  wave m a * diagonal (fun i => Real.sqrt ((mass m a i + r)⁻¹))

private theorem factor (hm : ∀ x, 0 ≤ m x) (hr : 0 < r) (a : X → I) :
    clamp m a r = scaled m a r * (scaled m a r)ᵀ := by
  let d (i : I) := Real.sqrt ((mass m a i + r)⁻¹)
  have h (i : I) : d i * d i = (mass m a i + r)⁻¹ :=
    Real.mul_self_sqrt (inv_nonneg.mpr (denominator_pos hm hr a i).le)
  symm
  calc
    _ = wave m a * ((diagonal d * diagonal d) * (wave m a)ᵀ) := by
      simp only [scaled,d,transpose_mul,diagonal_transpose,Matrix.mul_assoc]
    _ = _ := by simp only [clamp,diagonal_mul_diagonal,h,Matrix.mul_assoc]

private theorem scaled_gram (hm : ∀ x, 0 ≤ m x) (hr : 0 < r) (a : X → I) :
    (scaled m a r)ᵀ * scaled m a r = diagonal (fun i => mass m a i / (mass m a i + r)) := by
  let d (i : I) := Real.sqrt ((mass m a i + r)⁻¹)
  have h (i : I) : d i * (mass m a i * d i) = mass m a i / (mass m a i + r) := by
    rw [show d i * (mass m a i * d i) = mass m a i * (d i * d i) by ring,
      show d i * d i = (mass m a i + r)⁻¹ from
        Real.mul_self_sqrt (inv_nonneg.mpr (denominator_pos hm hr a i).le),div_eq_mul_inv]
  calc
    _ = diagonal d * (((wave m a)ᵀ * wave m a) * diagonal d) := by
      simp only [scaled,d,transpose_mul,diagonal_transpose,Matrix.mul_assoc]
    _ = _ := by simp only [gram hm,diagonal_mul_diagonal,h]

theorem clamp_posSemidef (hm : ∀ x, 0 ≤ m x) (hr : 0 < r) (a : X → I) :
    (clamp m a r).PosSemidef := by
  rw [factor hm hr a]
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose (scaled m a r)

variable [DecidableEq X]

omit [DecidableEq X] in
private theorem gram_pos (T : Matrix X X ℝ) : (Tᵀ * T).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self T

theorem clamp_le_one (hm : ∀ x, 0 ≤ m x) (hr : 0 < r) (a : X → I) :
    clamp m a r ≤ (1 : Matrix X X ℝ) := by
  let P := clamp m a r
  let W := scaled m a r
  have hW : (1 - Wᵀ * W).PosSemidef := by
    change (1 - (scaled m a r)ᵀ * scaled m a r).PosSemidef
    rw [scaled_gram hm hr a]
    rw [← diagonal_one, diagonal_sub]
    exact posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (ratio_lt_one hm hr a i).le
  have he : W * (Wᵀ * W) * Wᵀ = (W * Wᵀ) * (W * Wᵀ) := by simp only [Matrix.mul_assoc]
  have hdiff : (P - P * P).PosSemidef := by
    have hh := hW.mul_mul_conjTranspose_same W
    have hf : P = W * Wᵀ := factor hm hr a
    simpa only [conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_one,he,← hf] using hh
  have hgram := gram_pos (1 - P)
  apply Matrix.le_iff.mpr
  change (1 - P).PosSemidef
  have hP : Pᵀ = P := clamp_transpose m a r
  have hsum := hgram.add hdiff
  rw [transpose_sub,transpose_one,hP] at hsum
  convert hsum using 1
  noncomm_ring

theorem norm_clamp_le_one (hm : ∀ x, 0 ≤ m x) (hr : 0 < r) (a : X → I) :
    ‖clamp m a r‖ ≤ 1 := by
  let W := scaled m a r
  have hW : ‖Wᵀ * W‖ ≤ 1 := by
    change ‖(scaled m a r)ᵀ * scaled m a r‖ ≤ 1
    rw [scaled_gram hm hr a,l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      (Real.norm_of_nonneg (ratio_nonneg hm hr a i)).trans_le (ratio_lt_one hm hr a i).le
  have h : ‖W‖ * ‖W‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self,conjTranspose_eq_transpose_of_trivial]
    exact hW
  rw [factor hm hr a]
  refine (l2_opNorm_mul W Wᵀ).trans ?_
  rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp
end
