module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Point.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Scale
import Mathlib.Tactic.Positivity

/-! When one endpoint is near the layer, the single-root estimate
at the other endpoint already controls the whole bridge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Point

open NonGaussian NonGaussian.Bridge
open NonGaussian.Threshold (betaChi_pos)
open Current.Twist.Row Current.Twist.Row.Aperture.Time
open Thermal.Length Thermal.Length.Arrival
open Critical.Cut (box_subset)

variable {N d i l t L : ℕ} {q : ↥(box N) → ℝ} {z : Site}
    {A : Finset Site} {a b : ↥(box N)} {K U s h : ℝ}

theorem mean_lower (hc : Linear.Clear q z (L*t)) (hL : 3 ≤ L)
    (hw : Label.Diagonal.Local (graph N) q (box (3*t)) (place N z) A U s h)
    (ha : cube z (2*t) a) :
    s ≤ Linear.mean betaChi_pos.le q a z (3*t) := by
  have hi : a.val-z ∈ box (3*t) := box_subset (by omega : 2*t ≤ 3*t) ha
  have he : place N z (a.val-z) = a := by
    apply Subtype.ext
    rw [place_eq hc.room _ (box_subset (Nat.mul_le_mul_right _ hL) hi),add_sub_cancel]
  rw [Linear.mean,le_div_iff₀ hw.card_pos]
  have ht := Finset.sum_le_sum (s := box (3*t)) fun u hu =>
    hw.lower (a.val-z) (hw.inside hi) u (hw.inside hu)
  rw [he,Finset.sum_const,nsmul_eq_mul,mul_comm _ s] at ht
  exact ht

theorem near (hK : 0 ≤ K) (hl : 4 ≤ l) (hr : Linear.Root betaChi_pos.le K N l i)
    (hd : l+8 ≤ d) (ht : t = d * 2^i)
    (hL : 10 ≤ L) (hc : Linear.Clear q z (L*t))
    (hw : Label.Diagonal.Local (graph N) q (box (3*t)) (place N z) A U s h)
    (ha : cube z (2*t) a) (hb : ¬cube z (10*t) b) :
    response (graph N) q a b * s ≤
      Linear.price K d * product (graph N) q a b (box (3*t)) (place N z) := by
  have hu := hr.endpoint critical_band hK hl (show 1 ≤ d by omega)
    ((Nat.mul_le_mul_right _ hd).trans_eq ht.symm) ht.le
    (clear_small hc (Nat.mul_le_mul_right _ hL)) hb ha
  rw [response_comm] at hu
  rw [product_eq]
  exact (mul_le_mul hu (mean_lower hc (by omega) hw ha) hw.positive.le
    ((response_nonneg ..).trans hu)).trans_eq (by unfold Linear.mean; ring)

theorem hit_le (hc : Linear.Clear q z (L*t)) (a b : ↥(box N)) (r : ℕ) :
    hit N q z r a b ≤ response (graph N) q a b :=
  ENNReal.toReal_le_of_le_ofReal (response_nonneg ..) (visit_le _ hc.nonneg)

theorem squared (hw : Label.Diagonal.Local (graph N) q (box (3*t))
      (place N z) A U s h) (a b : ↥(box N)) {j : Site} (hj : j ∈ box (3*t))
    {r : ℕ} (ht : hit N q z r a b * s ≤
      K * product (graph N) q a b (box (3*t)) (place N z)) :
    hit N q z r a b ^ 2 * h ≤
      (K^2 * fee U) * response (graph N) q a b *
        four (graph N) a b (place N z j) (place N z j) q := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hw.positive)
  have h₀ := pow_le_pow_left₀ (mul_nonneg ENNReal.toReal_nonneg hw.positive.le) ht 2
  rw [mul_pow,mul_pow] at h₀
  have h₁ := mul_le_mul_of_nonneg_right h₀ hw.double.le
  have h₂ := mul_le_mul_of_nonneg_left (product_point hw hj a b) (sq_nonneg K)
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Point
