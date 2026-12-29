module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Layer.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import Mathlib.Tactic.Ring

/-! The open layer retains the transverse periodic bonds and the nonwrapping
horizontal bonds. Opening the horizontal seam costs at most one bond per
transverse coordinate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column.Layer

open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open Heat
open scoped Classical InnerProductSpace

private noncomputable def wrap (n : ℕ) (m b : ℕ+) (x : Flat.Layer n m b) : ℝ :=
  ∏ y : ZMod b.val, Kernel.bond betaChi
    (Angular.canonical n (x (-1, y))) (Angular.canonical n (x (0, y)))

private theorem wrap_pos (n : ℕ) (m b : ℕ+) (x : Flat.Layer n m b) :
    0 < wrap n m b x :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

theorem weight_eq_product (n : ℕ) (m b : ℕ+) (x : Flat.Layer n m b) :
    weight n m b x = (Fintype.card (Flat.Layer n m b) : ℝ)⁻¹ *
      (∏ a ∈ (Finset.univ.erase (-1) : Finset (ZMod m.val)), ∏ y : ZMod b.val,
        Kernel.bond betaChi
          (Angular.canonical n (x (a, y))) (Angular.canonical n (x (a + 1, y)))) *
      ∏ p : Flat.Section m b, Kernel.bond betaChi
        (Angular.canonical n (x p)) (Angular.canonical n (x (p + (0, 1)))) := by
  have hb (a b : Angular.Bits n) :
      Kernel.bond (betaChi / 2) (Angular.canonical n a) (Angular.canonical n b) ^ 2 =
        Kernel.bond betaChi (Angular.canonical n a) (Angular.canonical n b) := by
    rw [Kernel.bond, Kernel.bond, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsplit :
      (∏ p : Flat.Section m b, Kernel.bond betaChi
        (Angular.canonical n (x p)) (Angular.canonical n (x (p + (1, 0))))) =
      (∏ a ∈ (Finset.univ.erase (-1) : Finset (ZMod m.val)), ∏ y : ZMod b.val,
        Kernel.bond betaChi
          (Angular.canonical n (x (a, y))) (Angular.canonical n (x (a + 1, y)))) *
      wrap n m b x := by
    rw [Fintype.prod_prod_type]
    simp only [Prod.mk_add_mk, add_zero]
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (-1))]
    simp only [wrap, neg_add_cancel]
  change Board.Space.flatWeight n m b x / wrap n m b x = _
  rw [Board.Space.flatWeight]
  simp only [Kernel.half, ← Finset.prod_pow, mul_pow, hb, Finset.prod_mul_distrib, hsplit]
  apply (div_eq_iff (wrap_pos n m b x).ne').2
  ring

theorem weight_nonneg (n : ℕ) (m b : ℕ+) (x : Flat.Layer n m b) :
    0 ≤ weight n m b x := by
  change 0 ≤ Board.Space.flatWeight n m b x / wrap n m b x
  exact div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _))
    (wrap_pos n m b x).le

theorem weight_le (n : ℕ) (m b : ℕ+) (x : Flat.Layer n m b) :
    weight n m b x ≤ Real.exp (betaChi * (b.val : ℝ)) * Board.Space.flatWeight n m b x := by
  have hbond (s t : Spin 2) : Real.exp (-betaChi) ≤ Kernel.bond betaChi s t := by
    have hinner : |⟪s.val, t.val⟫_ℝ| ≤ 1 := by
      simpa only [norm_eq_of_mem_sphere, one_mul] using abs_real_inner_le_norm s.val t.val
    apply Real.exp_le_exp.mpr
    rw [← mul_neg_one betaChi]
    exact mul_le_mul_of_nonneg_left (abs_le.mp hinner).1 NonGaussian.Threshold.betaChi_pos.le
  have hwrap : Real.exp (-(betaChi * (b.val : ℝ))) ≤ wrap n m b x := by
    calc
      _ = (Real.exp (-betaChi)) ^ b.val := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
      _ = ∏ _y : ZMod b.val, Real.exp (-betaChi) := by
        simp only [Finset.prod_const, Finset.card_univ, ZMod.card]
      _ ≤ wrap n m b x :=
        Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun _ _ => hbond _ _
  have hw : 0 ≤ Board.Space.flatWeight n m b x :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)
  change Board.Space.flatWeight n m b x / wrap n m b x ≤ _
  calc
    _ ≤ Board.Space.flatWeight n m b x / Real.exp (-(betaChi * (b.val : ℝ))) :=
      div_le_div_of_nonneg_left hw (Real.exp_pos _) hwrap
    _ = _ := by rw [Real.exp_neg, div_inv_eq_mul, mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column.Layer
end
