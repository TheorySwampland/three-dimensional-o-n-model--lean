module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Jet.Cost

/-! Control the multiplication of a small mixing error by the two unbounded densities using their own fourth moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch

open Finset WordJet
open Magnetic.Word.Cross (Push)
open scoped Classical

variable {Y I J Ω : Type} [Fintype Y] [Fintype I] [Fintype J] [Fintype Ω]
    {δ T K : ℝ} {d : ℕ}

theorem product_square (a b : ℝ) : |a*b|^2 ≤ |a|^4 + |b|^4 := by
  rw [abs_mul,mul_pow]
  linarith only [sq_nonneg (|a|^2 - |b|^2),sq_nonneg (|a|^2),sq_nonneg (|b|^2)]

theorem mixed_error {u v a c : Ω → ℝ} (ht : 0 < T)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (he : ∑ x, |u x - v x| ≤ δ)
    (ha : size u a 4 ≤ K) (hc : size u c 4 ≤ K)
    (ha' : size v a 4 ≤ K) (hc' : size v c 4 ≤ K) :
    ∑ x, |(u x - v x) * (a x * c x)| ≤ T*δ + T⁻¹*(4*K) := by
  have hh : ∑ x, (u x+v x)*|a x*c x|^2 ≤ 4*K := by
    refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (product_square (a x) (c x)) (add_nonneg (hu x) (hv x))) ?_
    simp only [add_mul,mul_add,sum_add_distrib]
    unfold size at ha hc ha' hc'
    linarith only [ha,hc,ha',hc']
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he ht.le)
    (mul_le_mul_of_nonneg_left hh (inv_pos.mpr ht).le))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [abs_mul]
  exact TreeJet.mass_square ht (hu x) (hv x) _

theorem twice (a b : ℝ) : |a|^2*|b| ≤ |a|^4 + |b|^2 := by
  linarith only [sq_nonneg (|a|^2 - |b|),sq_nonneg (|a|^2),sq_nonneg |b|]

theorem price (ht : 0 < T) (a : ℝ) : |a| ≤ T + T⁻¹*|a|^2 := by
  have h := TreeJet.weighted_square ht |a| 1
  linarith only [h,ht,mul_nonneg (inv_pos.mpr ht).le (sq_nonneg |a|)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Switch
end
