module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Window

/-! Charge a marked time either to the loss or to its second
moment. The cutoff is deterministic and no conditioning on positive
bridge mass is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open NonGaussian.Bridge
open Scaling.Thermal.Length.Weak.Loss (damage damage_nonneg)

private theorem split_time {T R N m K d F : ℝ} (hR : 0 ≤ R) (hN : 0 ≤ N)
    (hm : 0 ≤ m) (hK : 0 ≤ K) (hd : 0 ≤ d) (hf : 0 ≤ F)
    (h : N*m*T - N*F ≤ K*d*T) :
    8*R*N*m*T - 8*R*N*F - N*m*T^2 ≤ 64*R^2*K*d := by
  rcases le_total T (8*R) with ht | ht
  · have hh := mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_left ht (mul_nonneg hK hd))) hR
    linarith only [hh, mul_nonneg (mul_nonneg hN hm) (sq_nonneg T)]
  have ht' : 0 ≤ T := le_trans (by positivity) ht
  have hh := mul_le_mul_of_nonneg_left ht (mul_nonneg (mul_nonneg hN hm) ht')
  linarith only [hh, show 0 ≤ 8*R*N*F by positivity, show 0 ≤ 64*R^2*K*d by positivity]

variable {I E α : Type} [Fintype I] [Fintype E]
    (G : Graph I E) (q : I → ℝ) (P : α → I)
    {D : Finset α} {K m R : ℝ} (W : Window D K)

theorem marked_lower (hl : ∀ i ∈ D, m ≤ rectangle G P (W.near i) (W.far i) q)
    {r : I → ℝ} (hr : r ≤ q) :
    (D.card:ℝ)^2 * m * clock q D P r - (D.card:ℝ)^2 * marked G q P W r ≤
      K * damage G q D P r * clock q D P r := by
  simp only [clock, marked, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have ht := sub_nonneg.mpr (hr (P i))
  have hh := (mul_le_mul_of_nonneg_left (sub_le_sub_right (hl i hi)
    (rectangle G P (W.near i) (W.far i) r)) (sq_nonneg ((D.card:ℝ)))).trans
      (rectangle_drop G q P W hr hi)
  linarith only [mul_le_mul_of_nonneg_right hh ht]

theorem marked_absorb (hm : 0 ≤ m) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hl : ∀ i ∈ D, m ≤ rectangle G P (W.near i) (W.far i) q)
    {r : I → ℝ} (hr : r ≤ q) :
    8*R*(D.card:ℝ)^2*m*clock q D P r - 8*R*(D.card:ℝ)^2*marked G q P W r -
      (D.card:ℝ)^2*m*(clock q D P r)^2 ≤ 64*R^2*K*damage G q D P r :=
  split_time hR (sq_nonneg _) hm hK (damage_nonneg G q D P hr)
    (marked_nonneg G q P W hr) (marked_lower G q P W hl hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
