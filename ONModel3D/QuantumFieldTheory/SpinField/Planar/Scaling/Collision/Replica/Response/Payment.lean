module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Payment.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Payment.Tail
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Gram
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Base

/-! The same residual scan pays for both parts of the loss above a cutoff.
There is no division by the weight of a charge sector. The short pairs
can be any set of ordered pairs, including coincident labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E]

theorem pays (g : Graph I E) {w : I → ℝ} (hw : 0 ≤ w) (A : Finset (I × I))
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) : Pays g w (cost g w A K t) (K + (4*t)⁻¹) := by
  intro r h0 h1 p
  let m (i : I) := w i * (1 - r i ^ 2)
  have hm : 0 ≤ m := fun i => mul_nonneg (hw i) (sub_nonneg.mpr (pow_le_one₀ (h0 i) (h1 i)))
  rw [scan_cost]
  refine (mul_le_mul_of_nonneg_right (Payment.excess_le hm A hK ht)
    (scan_one_nonneg g h0 p)).trans ?_
  rw [mul_assoc t, add_mul, mul_assoc (3 : ℝ), mul_assoc K⁻¹, Finset.sum_mul, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by norm_num))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (inv_nonneg.mpr hK.le))) ht.le
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (scan_pair g h0 h1 p (response g 1 a.1 a.2) a.1 a.2) (mul_nonneg (hw a.1) (hw a.2)))
    unfold m
    ac_rfl
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (scan_triple g h0 h1 p a.1 a.2.1 a.2.2)
      (mul_nonneg (mul_nonneg (hw a.1) (hw a.2.1)) (hw a.2.2)))
    unfold m
    ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
