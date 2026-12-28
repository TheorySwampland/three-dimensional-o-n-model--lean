module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Letter.Close
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A stabilized weighted Euclidean denominator. The bound for
each weighted coordinate permits differences of squares without
a cutoff on the input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize

variable {I : Type} [Fintype I] {a : I → ℝ} {t : ℝ}

def size (a : I → ℝ) (t : ℝ) (x : I → ℝ) := Real.sqrt (t^2 + ∑ i, a i * x i ^ 2)

theorem size_sq (ha : ∀ i, 0 ≤ a i) (t : ℝ) (x : I → ℝ) :
    size a t x ^ 2 = t^2 + ∑ i, a i * x i ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (ha i) (sq_nonneg _)))

theorem le_size (ha : ∀ i, 0 ≤ a i) (t : ℝ) (x : I → ℝ) : t ≤ size a t x := by
  refine (le_abs_self t).trans ?_
  refine (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ size a t x from Real.sqrt_nonneg _)).mp ?_
  rw [sq_abs,size_sq ha]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _))

theorem coordinate (ha : ∀ i, 0 ≤ a i) (t : ℝ) (x : I → ℝ) (i : I)
    {v : ℝ} (hv : v^2 ≤ a i) : |v| * |x i| ≤ size a t x := by
  refine (sq_le_sq₀ (by positivity) (show 0 ≤ size a t x from Real.sqrt_nonneg _)).mp ?_
  rw [mul_pow,sq_abs,sq_abs,size_sq ha]
  exact (mul_le_mul_of_nonneg_right hv (sq_nonneg _)).trans
    ((Finset.single_le_sum (f := fun j => a j * x j ^ 2)
      (fun j _ => mul_nonneg (ha j) (sq_nonneg _)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (sq_nonneg _)))

theorem size_lipschitz (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ 1)
    (ht : 0 < t) (x y : I → ℝ) :
    |size a t x - size a t y| ≤ ∑ i, |x i - y i| := by
  have hx := ht.trans_le (le_size ha t x)
  have hy := ht.trans_le (le_size ha t y)
  apply le_of_mul_le_mul_right _ (add_pos hx hy)
  rw [← abs_of_pos (add_pos hx hy),← abs_mul,mul_comm (_ - _) (_ + _),← sq_sub_sq,
    size_sq ha,size_sq ha,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,
    abs_of_pos (add_pos hx hy),Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  have hh : a i ^ 2 ≤ a i := by
    rw [sq]
    exact mul_le_of_le_one_right (ha i) (hb i)
  rw [← mul_sub,sq_sub_sq,abs_mul,abs_mul,← mul_assoc,mul_comm (_ * _) |x i - y i|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)).trans
    (by rw [mul_add]; exact add_le_add (coordinate ha t x i hh) (coordinate ha t y i hh))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize
end
