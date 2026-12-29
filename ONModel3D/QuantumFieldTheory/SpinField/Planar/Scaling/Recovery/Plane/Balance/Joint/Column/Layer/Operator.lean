module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Layer
import Mathlib.Tactic.Ring

/-! # The operator norm of an open layer with a bounded reading -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column.Layer

open Matrix Heat
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical Matrix.Norms.L2Operator

/-- The last layer retains the open horizontal weight and inserts the
prescribed real multiplier. -/
def modified (n : ℕ) (m b : ℕ+) (f : Flat.Layer n m b → ℝ) :=
  Board.Space.chain (Board.Layer.legs n) (fun x => weight n m b x * f x)

private theorem flatWeight_pos (n : ℕ) (m b : ℕ+) (x : Flat.Layer n m b) :
    0 < Board.Space.flatWeight n m b x := by
  have hc : (0 : ℝ) < Fintype.card (Flat.Layer n m b) := Nat.cast_pos.mpr Fintype.card_pos
  have hh : 0 < Kernel.half betaChi (Angular.canonical n) (·+(1,0)) (·+(0,1)) x :=
    Finset.prod_pos fun _ _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)
  exact mul_pos (inv_pos.mpr hc) (pow_pos hh _)

/-- Opening the horizontal seam costs at most one bond per transverse
coordinate, even after adding a multiplier of absolute value at most one. -/
theorem modified_norm (n : ℕ) (m b : ℕ+) (f : Flat.Layer n m b → ℝ)
    (hf : ∀ x, |f x| ≤ 1) :
    ‖modified n m b f‖ ≤ Real.exp (betaChi * (b.val : ℝ)) * ‖Flat.layer n m b‖ := by
  let G := Board.Space.gram n m b
  let D (x : Flat.Layer n m b) := weight n m b x / Board.Space.flatWeight n m b x * f x
  have hcoeff (x : Flat.Layer n m b) :
      Board.Space.flatWeight n m b x * D x = weight n m b x * f x := by
    calc
      _ = (weight n m b x / Board.Space.flatWeight n m b x * Board.Space.flatWeight n m b x) *
          f x := by dsimp only [D]; ring
      _ = _ := by rw [div_mul_cancel₀ _ (flatWeight_pos n m b x).ne']
  have hfactor : modified n m b f = G * diagonal D * Gᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [modified, Board.Space.chain, Matrix.of_apply,
      Matrix.mul_diagonal, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hG : G i x * G j x = Board.Space.flatWeight n m b x *
        Board.Layer.legs n x i * Board.Layer.legs n x j := by
      simp only [G, Board.Space.gram, Matrix.of_apply]
      rw [Board.Space.flatWeight, div_mul_div_comm, ← pow_two (Real.sqrt _),
        Real.sq_sqrt (Nat.cast_nonneg _), div_eq_mul_inv]
      ring
    rw [mul_right_comm (G i x) (D x) (G j x), hG]
    calc
      _ = (Board.Space.flatWeight n m b x * D x) *
          Board.Layer.legs n x i * Board.Layer.legs n x j := by rw [hcoeff]
      _ = _ := by ring
  have hD (x : Flat.Layer n m b) : ‖D x‖ ≤ Real.exp (betaChi * (b.val : ℝ)) := by
    have hw := flatWeight_pos n m b x
    have hratio : weight n m b x / Board.Space.flatWeight n m b x ≤
        Real.exp (betaChi * (b.val : ℝ)) :=
      (div_le_iff₀ hw).2 (weight_le n m b x)
    have hnonneg : 0 ≤ weight n m b x / Board.Space.flatWeight n m b x :=
      div_nonneg (weight_nonneg n m b x) hw.le
    rw [Real.norm_eq_abs]
    change |(weight n m b x / Board.Space.flatWeight n m b x)*f x| ≤ _
    rw [abs_mul, abs_of_nonneg hnonneg]
    exact (mul_le_of_le_one_right hnonneg (hf x)).trans hratio
  have hd : ‖diagonal D‖ ≤ Real.exp (betaChi * (b.val : ℝ)) := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
    exact hD
  have hT : ‖Gᵀ‖ = ‖G‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hg : ‖G‖ * ‖Gᵀ‖ = ‖Flat.layer n m b‖ := by
    have hs := l2_opNorm_conjTranspose_mul_self Gᵀ
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hT] at hs
    calc
      _ = ‖G * Gᵀ‖ := by rw [hT, hs]
      _ = ‖Board.Space.flat n m b‖ := congrArg norm (Board.Space.gram_mul_transpose n m b)
      _ = _ := (Board.Space.flat_data n m b).2.1
  rw [hfactor]
  calc
    _ ≤ (‖G‖ * ‖diagonal D‖) * ‖Gᵀ‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (‖G‖ * Real.exp (betaChi * (b.val : ℝ))) * ‖Gᵀ‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by rw [mul_comm ‖G‖, mul_assoc, hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column.Layer
end
