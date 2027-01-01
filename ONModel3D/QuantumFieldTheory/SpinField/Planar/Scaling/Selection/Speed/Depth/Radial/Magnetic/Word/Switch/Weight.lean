module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch.Product

/-! The local observation error is integrated against the old prefix with no pointwise bound on the prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch

open Finset WordJet
open Magnetic.Word.Cross (Push)
open scoped Classical

variable {Y I J Ω : Type} [Fintype Y] [Fintype I] [Fintype J] [Fintype Ω]
    {δ T K : ℝ} {d : ℕ}

theorem weighted_error {u v a b c : Ω → ℝ} (ht : 0 < T)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (he : ∑ x, |u x*c x - v x*b x| ≤ δ)
    (ha : size u a 4 ≤ K) (hc : size u c 2 ≤ K)
    (ha' : size v a 4 ≤ K) (hb : size v b 2 ≤ K) :
    ∑ x, |a x * (u x*c x - v x*b x)| ≤ T*δ + T⁻¹*(4*K) := by
  have hh : ∑ x, |a x|^2 * |u x*c x-v x*b x| ≤ 4*K := by
    have hm (x : Ω) : |a x|^2 * |u x*c x-v x*b x| ≤
        u x*(|a x|^4+|c x|^2) + v x*(|a x|^4+|b x|^2) := by
      refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (hu x),abs_of_nonneg (hv x),mul_add,
        mul_left_comm,mul_left_comm _ (v x)]
      exact add_le_add (mul_le_mul_of_nonneg_left (twice ..) (hu x))
        (mul_le_mul_of_nonneg_left (twice ..) (hv x))
    refine le_trans (sum_le_sum fun x _ => hm x) ?_
    simp only [mul_add,sum_add_distrib]
    exact (add_le_add (add_le_add ha hc) (add_le_add ha' hb)).trans_eq (by ring)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he ht.le)
    (mul_le_mul_of_nonneg_left hh (inv_pos.mpr ht).le))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [abs_mul,← mul_assoc T⁻¹,← add_mul]
  exact mul_le_mul_of_nonneg_right (price ht _) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch
end
