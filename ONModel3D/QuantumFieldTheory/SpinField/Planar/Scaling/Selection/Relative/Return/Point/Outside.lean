module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Point.Near
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common averaging window for the near and distant endpoints.
Its diagonal will be sampled on the prescribed lattice layer. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Point

open NonGaussian NonGaussian.Bridge
open NonGaussian.Threshold (betaChi_pos)
open Current.Twist.Row Current.Twist.Row.Aperture.Time
open Thermal.Length Thermal.Length.Arrival
open Critical.Cut (box_subset)

variable {N d i l r t L : ℕ} {q : ↥(box N) → ℝ} {z : Site}
    {A : Finset Site} {a b : ↥(box N)} {K M U s h : ℝ}

private theorem larger (ht : t = 8*r) :
    product (graph N) q a b (box (3*r)) (place N z) ≤
      ((8:ℝ)^3)^2 * product (graph N) q a b (box (3*t)) (place N z) := by
  have he (x : ↥(box N)) :
      Linear.mean betaChi_pos.le q x z (3*r) ≤
        (8:ℝ)^3 * Linear.mean betaChi_pos.le q x z (3*t) := by
    have hr : ‖(0:Site)‖ + (↑(3*r:ℕ):ℝ) ≤ (↑(3*t:ℕ):ℝ) := by
      rw [norm_zero,zero_add]
      exact Nat.cast_le.mpr (by omega)
    simpa only [add_zero,Nat.cast_ofNat] using
      Linear.mean_shift betaChi_pos.le q x (by decide : 1 ≤ 8) (by omega) (z := z) hr
  rw [product_eq,product_eq]
  have hn (x : ↥(box N)) : 0 ≤ Linear.mean betaChi_pos.le q x z (3*r) :=
    Linear.mean_nonneg _
  exact (mul_le_mul (he a) (he b) (hn b) ((hn a).trans (he a))).trans_eq
    (by unfold Linear.mean; ring)

theorem distant (hK : 0 ≤ K) (hl : 4 ≤ l) (hr : Linear.Root betaChi_pos.le K N l i)
    (hd : l+8 ≤ d) (he : r = d * 2^i) (ht : t = 8*r)
    (hL : 10 ≤ L) (hc : Linear.Clear q z (L*t))
    (ha : ¬cube z (10*r) a) (hb : ¬cube z (10*r) b)
    (hM : 0 ≤ M) (hs : s ≤ M * g betaChi i) :
    hit N q z r a b * s ≤
      (M * Linear.price K d ^ 2 * ((8:ℝ)^3)^2) *
        product (graph N) q a b (box (3*t)) (place N z) := by
  have h₁ : 10*r ≤ L*t :=
    (show 10*r ≤ 10*t by omega).trans (Nat.mul_le_mul_right _ hL)
  have hu := hr.product_bound critical_band hK hl (show 1 ≤ d by omega)
    ((Nat.mul_le_mul_right _ hd).trans_eq he.symm) he.le
    (clear_small hc h₁) ha hb
  refine (mul_le_mul_of_nonneg_left hs ENNReal.toReal_nonneg).trans ?_
  rw [mul_left_comm]
  have hp := hu.trans (mul_le_mul_of_nonneg_left (larger ht) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left hp hM).trans_eq (by ring)

private theorem separated (hp : 0 < r) (ht : t = 8*r) (hab : (↑(100*r:ℕ):ℝ) ≤ ‖a.val-b.val‖)
    (ha : cube z (10*r) a) : ¬cube z (10*t) b := by
  intro hb
  have h := (Linear.triangle a.val z b.val)
  rw [norm_sub_rev z b.val] at h
  have hs := hab.trans (h.trans (add_le_add (Critical.mem_box_norm.mp ha)
    (Critical.mem_box_norm.mp hb)))
  rw [← Nat.cast_add,Nat.cast_le] at hs
  omega

theorem together (hK : 0 ≤ K) (hl : 4 ≤ l) (hr : Linear.Root betaChi_pos.le K N l i)
    (hd : l+8 ≤ d) (he : r = d * 2^i) (ht : t = 8*r)
    (hL : 10 ≤ L) (hc : Linear.Clear q z (L*t))
    (hw : Label.Diagonal.Local (graph N) q (box (3*t)) (place N z) A U s h)
    (hM : 0 ≤ M) (hs : s ≤ M * g betaChi i)
    (hab : (↑(100*r:ℕ):ℝ) ≤ ‖a.val-b.val‖) :
    hit N q z r a b * s ≤
      max (Linear.price K (8*d)) (M * Linear.price K d ^ 2 * ((8:ℝ)^3)^2) *
        product (graph N) q a b (box (3*t)) (place N z) := by
  have hn := mul_le_mul_of_nonneg_right (hit_le hc a b r) hw.positive.le
  have hh : t = 8*d * 2^i := by rw [ht,he,Nat.mul_assoc]
  have hd' : l+8 ≤ 8*d := by omega
  have hu : 10*r ≤ 2*t := by omega
  have hp : 0 < r := he.symm ▸ Nat.mul_pos (by omega) (by positivity)
  by_cases ha : cube z (10*r) a
  · exact (hn.trans (near hK hl hr hd' hh hL hc hw (box_subset hu ha)
      (separated hp ht hab ha))).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (product_nonneg ..))
  by_cases hb : cube z (10*r) b
  · have hs' := near hK hl hr hd' hh hL hc hw (box_subset hu hb)
      (separated hp ht ((norm_sub_rev a.val b.val) ▸ hab) hb)
    rw [response_comm,product_eq,mul_comm (_ / _)] at hs'
    rw [product_eq]
    exact (hn.trans hs').trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (by rw [← product_eq]; exact product_nonneg ..))
  exact (distant hK hl hr hd he ht hL hc ha hb hM hs).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (product_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Point
