module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Strip.Width
import Mathlib.Tactic.Ring

/-! The periodic flat weight factors into the time weights of the paired
columns, the internal spatial bonds, and the two unmarked seams. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space

open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical InnerProductSpace

private theorem mass_product (n : ℕ) (T w : ℕ+) :
    (Fintype.card (Flat.Layer n T (2 * w)) : ℝ)⁻¹ =
      ∏ _i : Fin w.val, ∏ _t : Fin T.val, Double.mass n := by
  have hsize : T.val * (2 * w).val = 2 * T.val * w.val := by
    change T.val * (2 * w.val) = _
    ring
  have hc : Fintype.card (Flat.Layer n T (2 * w)) =
      (Fintype.card (Angular.Bits n)) ^ (2 * T.val * w.val) := by
    unfold Flat.Layer Flat.Section
    rw [Fintype.card_fun, Fintype.card_prod, ZMod.card, ZMod.card, hsize]
  rw [hc, Nat.cast_pow, ← inv_pow]
  simp only [Double.mass, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

private theorem half_square (n : ℕ) (T w : ℕ+) (x : Flat.Layer n T (2 * w)) :
    Kernel.half betaChi (Angular.canonical n) (· + (1, 0)) (· + (0, 1)) x ^ 2 =
      (∏ p, Double.bond n (x p) (x (p + (1, 0)))) *
        ∏ p, Double.bond n (x p) (x (p + (0, 1))) := by
  have hb (a b : Angular.Bits n) :
      Kernel.bond (betaChi / 2) (Angular.canonical n a) (Angular.canonical n b) ^ 2 =
        Double.bond n a b := by
    rw [Double.bond, Kernel.bond, Kernel.bond, pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [Kernel.half, ← Finset.prod_pow, mul_pow, hb, Finset.prod_mul_distrib]

private theorem time_next (T w : ℕ+) (t : Fin T.val) (a : ZMod (2 * w).val) :
    ((ZMod.finEquiv T.val t, a) : Flat.Section T (2 * w)) + (1, 0) =
      (ZMod.finEquiv T.val (t + 1), a) := by
  apply Prod.ext
  · change ZMod.finEquiv T.val t + 1 = ZMod.finEquiv T.val (t + 1)
    simp only [map_add, map_one]
  · change a + 0 = a
    exact add_zero a

private theorem time_product (n : ℕ) (T w : ℕ+) (x : Strip n T w) :
    (∏ p, Double.bond n (spread n T w x p) (spread n T w x (p + (1, 0)))) =
      ∏ i, ∏ t, Double.parallel n (x i t) (x i (t + 1)) := by
  rw [strip_product T w]
  simp only [time_next, spread_left, spread_right, Double.parallel]

private theorem space_product (n : ℕ) (T w : ℕ+) (x : Strip n T w) :
    (∏ p, Double.bond n (spread n T w x p) (spread n T w x (p + (0, 1)))) =
      (∏ i, Double.across (x (lowerSite w i)) (x (upperSite w i))) *
        Double.port (fun _ => none) (x 0) * Double.port (fun _ => none) (x (lastSite w)) := by
  let left (i : Fin w.val) (t : Fin T.val) := Double.bond n (x i t).1
    (spread n T w x (ZMod.finEquiv T.val t, widthIndex w (Sum.inl i) + 1))
  let right (i : Fin w.val) (t : Fin T.val) := Double.bond n (x i t).2
    (spread n T w x (ZMod.finEquiv T.val t, widthIndex w (Sum.inr i) + 1))
  have hl (i : Fin (w.val - 1)) (t : Fin T.val) :
      left (lowerSite w i) t = Double.bond n (x (lowerSite w i) t).1 (x (upperSite w i) t).1 := by
    simp only [left, width_left_next, spread_left]
  have hr (i : Fin (w.val - 1)) (t : Fin T.val) :
      right (upperSite w i) t = Double.bond n (x (lowerSite w i) t).2 (x (upperSite w i) t).2 := by
    simp only [right, width_right_next, spread_right, Double.bond_comm]
  have hLast : (∏ t, left (lastSite w) t) = Double.port (fun _ => none) (x (lastSite w)) := by
    simp only [left, width_last_next, spread_right, Double.port, Double.endWeight]
  have hFirst : (∏ t, right 0 t) = Double.port (fun _ => none) (x 0) := by
    simp only [right, width_first_next, spread_left, Double.port, Double.endWeight, Double.bond_comm]
  have hAcross :
      (∏ i, ∏ t, left (lowerSite w i) t * right (upperSite w i) t) =
        ∏ i, Double.across (x (lowerSite w i)) (x (upperSite w i)) := by
    simp only [hl, hr, Double.across, Double.parallel]
  rw [strip_product T w]
  simp only [Prod.mk_add_mk, add_zero, spread_left, spread_right]
  change (∏ i, ∏ t, left i t * right i t) = _
  rw [← hAcross]
  simp only [Finset.prod_mul_distrib]
  rw [width_prod_last w (fun i => ∏ t, left i t),
    width_prod_first w (fun i => ∏ t, right i t), hLast, hFirst]
  ring

theorem spread_weight (n : ℕ) (T w : ℕ+) (x : Strip n T w) :
    flatWeight n T (2 * w) (spread n T w x) =
      (∏ i, Double.siteWeight (x i)) *
        (∏ i, Double.across (x (lowerSite w i)) (x (upperSite w i))) *
        Double.port (fun _ => none) (x 0) * Double.port (fun _ => none) (x (lastSite w)) := by
  have hsite : (∏ _i : Fin w.val, ∏ _t : Fin T.val, Double.mass n) *
      (∏ i, ∏ t, Double.parallel n (x i t) (x i (t + 1))) =
        ∏ i, Double.siteWeight (x i) := by
    simp only [Double.siteWeight, Finset.prod_mul_distrib]
  rw [flatWeight, half_square, mass_product, time_product, space_product, ← hsite]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Space
