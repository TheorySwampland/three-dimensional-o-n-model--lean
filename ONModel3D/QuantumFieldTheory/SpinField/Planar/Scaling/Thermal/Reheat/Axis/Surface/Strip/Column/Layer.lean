module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Layer.Definition
import Mathlib.Tactic.Ring

/-! Open one horizontal seam on a thermal rectangle at a uniform cost per transverse coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Column.Layer

open Equator.Loop.Time.Light.Slab
open NonGaussian (betaChi)
open Planar.Recovery.Plane.Balance.Heat
open Planar.Recovery.Plane.Balance.Joint.Column.Layer (Face bind)
open Matrix
open scoped InnerProductSpace Classical Matrix.Norms.L2Operator

variable (β : Length.Band)

def weight (n : ℕ) (m b : ℕ+) (x : Flat.Layer n m b) : ℝ :=
  Strip.Board.Space.flatWeight β n m b x /
    ∏ y : ZMod b.val, Kernel.bond (β : ℝ)
      (Angular.canonical n (x (-1, y))) (Angular.canonical n (x (0, y)))

def layer (n : ℕ) (m b : ℕ+) :
    Face n b → Matrix (Flat.Layer n m b) (Flat.Layer n m b) ℝ :=
  Planar.Recovery.Plane.Balance.Heat.Board.Layer.layer (weight β n m b) (Strip.Board.Layer.legs β n)
    (fun x k => Strip.Board.Layer.legs β n (x ∘ bind m b) k)

private noncomputable def wrap (n : ℕ) (m b : ℕ+) (x : Flat.Layer n m b) : ℝ :=
  ∏ y : ZMod b.val, Kernel.bond (β : ℝ)
    (Angular.canonical n (x (-1, y))) (Angular.canonical n (x (0, y)))

private theorem wrap_pos (n : ℕ) (m b : ℕ+) (x : Flat.Layer n m b) :
    0 < wrap β n m b x :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

theorem weight_eq_product (n : ℕ) (m b : ℕ+) (x : Flat.Layer n m b) :
    weight β n m b x = (Fintype.card (Flat.Layer n m b) : ℝ)⁻¹ *
      (∏ a ∈ (Finset.univ.erase (-1) : Finset (ZMod m.val)), ∏ y : ZMod b.val,
        Kernel.bond (β : ℝ)
          (Angular.canonical n (x (a, y))) (Angular.canonical n (x (a + 1, y)))) *
      ∏ p : Flat.Section m b, Kernel.bond (β : ℝ)
        (Angular.canonical n (x p)) (Angular.canonical n (x (p + (0, 1)))) := by
  have hb (a b : Angular.Bits n) :
      Kernel.bond ((β : ℝ) / 2) (Angular.canonical n a) (Angular.canonical n b) ^ 2 =
        Kernel.bond (β : ℝ) (Angular.canonical n a) (Angular.canonical n b) := by
    rw [Kernel.bond, Kernel.bond, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsplit :
      (∏ p : Flat.Section m b, Kernel.bond (β : ℝ)
        (Angular.canonical n (x p)) (Angular.canonical n (x (p + (1, 0))))) =
      (∏ a ∈ (Finset.univ.erase (-1) : Finset (ZMod m.val)), ∏ y : ZMod b.val,
        Kernel.bond (β : ℝ)
          (Angular.canonical n (x (a, y))) (Angular.canonical n (x (a + 1, y)))) *
      wrap β n m b x := by
    rw [Fintype.prod_prod_type]
    simp only [Prod.mk_add_mk, add_zero]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (-1))]
    simp only [wrap, neg_add_cancel]
  change Strip.Board.Space.flatWeight β n m b x / wrap β n m b x = _
  rw [Strip.Board.Space.flatWeight]
  simp only [Kernel.half, ← Finset.prod_pow, mul_pow, hb, Finset.prod_mul_distrib, hsplit]
  apply (div_eq_iff (wrap_pos β n m b x).ne').2
  ring

theorem weight_nonneg (n : ℕ) (m b : ℕ+) (x : Flat.Layer n m b) :
    0 ≤ weight β n m b x := by
  change 0 ≤ Strip.Board.Space.flatWeight β n m b x / wrap β n m b x
  exact div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _))
    (wrap_pos β n m b x).le

theorem weight_le (n : ℕ) (m b : ℕ+) (x : Flat.Layer n m b) :
    weight β n m b x ≤ Real.exp (betaChi * (b.val : ℝ)) * Strip.Board.Space.flatWeight β n m b x := by
  have hbond (s t : Spin 2) : Real.exp (-betaChi) ≤ Kernel.bond (β : ℝ) s t := by
    have hinner : |⟪s.val, t.val⟫_ℝ| ≤ 1 := by
      simpa only [norm_eq_of_mem_sphere, one_mul] using abs_real_inner_le_norm s.val t.val
    apply Real.exp_le_exp.mpr
    refine (neg_le_neg β.property.2).trans ?_
    rw [← mul_neg_one (β : ℝ)]
    exact mul_le_mul_of_nonneg_left (abs_le.mp hinner).1 (Length.in_band β.property).1.le
  have hwrap : Real.exp (-(betaChi * (b.val : ℝ))) ≤ wrap β n m b x := by
    calc
      _ = (Real.exp (-betaChi)) ^ b.val := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
      _ = ∏ _y : ZMod b.val, Real.exp (-betaChi) := by
        simp only [Finset.prod_const, Finset.card_univ, ZMod.card]
      _ ≤ wrap β n m b x :=
        Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun _ _ => hbond _ _
  have hw : 0 ≤ Strip.Board.Space.flatWeight β n m b x :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)
  change Strip.Board.Space.flatWeight β n m b x / wrap β n m b x ≤ _
  calc
    _ ≤ Strip.Board.Space.flatWeight β n m b x / Real.exp (-(betaChi * (b.val : ℝ))) :=
      div_le_div_of_nonneg_left hw (Real.exp_pos _) hwrap
    _ = _ := by rw [Real.exp_neg, div_inv_eq_mul, mul_comm]

/-- The last layer retains the open horizontal weight and inserts the
prescribed real multiplier. -/
def modified (n : ℕ) (m b : ℕ+) (f : Flat.Layer n m b → ℝ) :=
  Planar.Recovery.Plane.Balance.Heat.Board.Space.chain (Strip.Board.Layer.legs β n) (fun x => weight β n m b x * f x)

private theorem flatWeight_pos (n : ℕ) (m b : ℕ+) (x : Flat.Layer n m b) :
    0 < Strip.Board.Space.flatWeight β n m b x := by
  have hc : (0 : ℝ) < Fintype.card (Flat.Layer n m b) := Nat.cast_pos.mpr Fintype.card_pos
  have hh : 0 < Kernel.half (β : ℝ) (Angular.canonical n) (·+(1,0)) (·+(0,1)) x :=
    Finset.prod_pos fun _ _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)
  exact mul_pos (inv_pos.mpr hc) (pow_pos hh _)

/-- Opening the horizontal seam costs at most one bond per transverse
coordinate, even after adding a multiplier of absolute value at most one. -/
theorem modified_norm (n : ℕ) (m b : ℕ+) (f : Flat.Layer n m b → ℝ)
    (hf : ∀ x, |f x| ≤ 1) :
    ‖modified β n m b f‖ ≤ Real.exp (betaChi * (b.val : ℝ)) * ‖Strip.Flat.layer β n m b‖ := by
  let G := Strip.Board.Space.gram β n m b
  let D (x : Flat.Layer n m b) := weight β n m b x / Strip.Board.Space.flatWeight β n m b x * f x
  have hcoeff (x : Flat.Layer n m b) :
      Strip.Board.Space.flatWeight β n m b x * D x = weight β n m b x * f x := by
    calc
      _ = (weight β n m b x / Strip.Board.Space.flatWeight β n m b x * Strip.Board.Space.flatWeight β n m b x) *
          f x := by dsimp only [D]; ring
      _ = _ := by rw [div_mul_cancel₀ _ (flatWeight_pos β n m b x).ne']
  have hfactor : modified β n m b f = G * diagonal D * Gᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [modified, Planar.Recovery.Plane.Balance.Heat.Board.Space.chain, Matrix.of_apply,
      Matrix.mul_diagonal, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hG : G i x * G j x = Strip.Board.Space.flatWeight β n m b x *
        Strip.Board.Layer.legs β n x i * Strip.Board.Layer.legs β n x j := by
      simp only [G, Strip.Board.Space.gram, Matrix.of_apply]
      rw [Strip.Board.Space.flatWeight, div_mul_div_comm, ← pow_two (Real.sqrt _),
        Real.sq_sqrt (Nat.cast_nonneg _), div_eq_mul_inv]
      ring
    rw [mul_right_comm (G i x) (D x) (G j x), hG]
    calc
      _ = (Strip.Board.Space.flatWeight β n m b x * D x) *
          Strip.Board.Layer.legs β n x i * Strip.Board.Layer.legs β n x j := by rw [hcoeff]
      _ = _ := by ring
  have hD (x : Flat.Layer n m b) : ‖D x‖ ≤ Real.exp (betaChi * (b.val : ℝ)) := by
    have hw := flatWeight_pos β n m b x
    have hratio : weight β n m b x / Strip.Board.Space.flatWeight β n m b x ≤
        Real.exp (betaChi * (b.val : ℝ)) :=
      (div_le_iff₀ hw).2 (weight_le β n m b x)
    have hnonneg : 0 ≤ weight β n m b x / Strip.Board.Space.flatWeight β n m b x :=
      div_nonneg (weight_nonneg β n m b x) hw.le
    rw [Real.norm_eq_abs]
    change |(weight β n m b x / Strip.Board.Space.flatWeight β n m b x)*f x| ≤ _
    rw [abs_mul, abs_of_nonneg hnonneg]
    exact (mul_le_of_le_one_right hnonneg (hf x)).trans hratio
  have hd : ‖diagonal D‖ ≤ Real.exp (betaChi * (b.val : ℝ)) := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
    exact hD
  have hT : ‖Gᵀ‖ = ‖G‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hg : ‖G‖ * ‖Gᵀ‖ = ‖Strip.Flat.layer β n m b‖ := by
    have hs := l2_opNorm_conjTranspose_mul_self Gᵀ
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hT] at hs
    calc
      _ = ‖G * Gᵀ‖ := by rw [hT, hs]
      _ = ‖Strip.Board.Space.flat β n m b‖ := congrArg norm (Strip.Board.Space.gram_mul_transpose β n m b)
      _ = _ := (Strip.Board.Space.flat_data β n m b).2.1
  rw [hfactor]
  calc
    _ ≤ (‖G‖ * ‖diagonal D‖) * ‖Gᵀ‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (‖G‖ * Real.exp (betaChi * (b.val : ℝ))) * ‖Gᵀ‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by rw [mul_comm ‖G‖, mul_assoc, hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Column.Layer
end
