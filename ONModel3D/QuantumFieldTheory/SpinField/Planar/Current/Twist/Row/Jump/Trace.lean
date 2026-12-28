module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Exchange

/-! Weighted visits on the zero-field graph, as in `twoleg/grid.md`
(14). The orientation Gram estimate and complex Wick inequality
suffice even when the observation map identifies some sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY
open Scaling.Thermal.Length.Arrival (four)

variable {I E α β : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) (q : I → ℝ) (T : Finset α) (P : α → I) (d : α → ℝ)
    (y v : I)

theorem wick (i j : I) :
    four G y v i j q ≤
      response G q y i * response G q j v + response G q y j * response G q i v := by
  have h := fourier_four_wick G (G.weaken_nonneg q) y v i j
  rw [four_formula, response_comm G q j v, response_comm G q i v]
  simp only [response]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

theorem trace_bound (hd : ∀ i ∈ T, 0 ≤ d i) :
    (∑ i ∈ T, d i * (response G q y (P i) * response G q (P i) v)) ^ 2 ≤
      response G q y v * (2 * ∑ i ∈ T, ∑ j ∈ T,
        d i * response G q y (P i) * (d j * response G q (P i) (P j)) *
          response G q (P j) v) := by
  refine (gram_weighted G q y v T P d).trans (mul_le_mul_of_nonneg_left ?_ (response_nonneg ..))
  let a (i j : α) := d i * response G q y (P i) * (d j * response G q (P i) (P j)) *
    response G q (P j) v
  have h (i : α) (hi : i ∈ T) (j : α) (hj : j ∈ T) :
      d i * d j * (response G q (P i) (P j) * four G y v (P i) (P j) q) ≤ a i j + a j i := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (wick G q y v (P i) (P j))
      (response_nonneg ..)) (mul_nonneg (hd i hi) (hd j hj))).trans_eq ?_
    unfold a
    rw [response_comm G q (P j) (P i)]
    ring
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum (h i hi)).trans_eq ?_
  have he : (∑ i ∈ T, ∑ j ∈ T, a j i) = ∑ i ∈ T, ∑ j ∈ T, a i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib,he,two_mul]
  rfl

variable (F : Finset β) (Q : β → I)

theorem trace_mix (hd : ∀ i ∈ T, 0 ≤ d i) :
    (∑ i ∈ T, d i * response G q y (P i) * (∑ v ∈ F, response G q (P i) (Q v))) ^ 2 ≤
      (∑ v ∈ F, response G q y (Q v)) * (2 * ∑ i ∈ T, ∑ j ∈ T,
        d i * response G q y (P i) * (d j * response G q (P i) (P j)) *
          ∑ v ∈ F, response G q (P j) (Q v)) := by
  let f (j : α) (v : β) := response G q (P j) (Q v)
  let b (i j : α) := d i * response G q y (P i) * (d j * response G q (P i) (P j))
  let g (i : α) (v : β) := d i * (response G q y (P i) * f i v)
  have hn (v : β) (_ : v ∈ F) : 0 ≤ 2 * ∑ i ∈ T, ∑ j ∈ T, b i j * f j v :=
    mul_nonneg zero_le_two (Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (mul_nonneg (hd i hi) (response_nonneg ..))
        (mul_nonneg (hd j hj) (response_nonneg ..))) (response_nonneg ..))
  have ht := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F
    (r := fun v => ∑ i ∈ T, g i v)
    (f := fun v => response G q y (Q v))
    (fun _ _ => response_nonneg ..) hn (fun v _ => trace_bound G q T P d y (Q v) hd)
  have he : (∑ v ∈ F, 2 * ∑ i ∈ T, ∑ j ∈ T, b i j * f j v) =
      2 * ∑ i ∈ T, ∑ j ∈ T, b i j * ∑ v ∈ F, f j v := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [he, Finset.sum_comm (s := F) (t := T)] at ht
  simpa only [b, g, ← Finset.mul_sum, ← mul_assoc, f] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
