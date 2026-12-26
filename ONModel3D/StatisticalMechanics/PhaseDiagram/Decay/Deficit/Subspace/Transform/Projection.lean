module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Basis
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Matrix.Restrict

/-! Orthogonal projection and the contraction of the complementary projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset Table.Partition

variable {A ε b : ℝ} {R r k : ℕ} {p : ℤ} {M : Mesh A R r p ε}
    {S : Finset Site}

namespace Basis

variable (P : Basis M k b)

/-- The same projection acting on a larger set, by zero extension. -/
def matrix (S : Finset Site) (x y : ↥S) : ℝ := P.lowKernel x.val y.val

theorem matrix_square (hS : M.whole ⊆ S) (x y : ↥S) :
    ∑ z : ↥S, P.matrix S x z * P.matrix S z y = P.matrix S x y := by
  unfold matrix
  rw [sum_coe_sort S (fun z => P.lowKernel x z * P.lowKernel z y),
    ← sum_subset hS (f := fun z => P.lowKernel x z * P.lowKernel z y) (fun z _ hz =>
      mul_eq_zero_of_left (by_contra fun h => hz (P.kernel_support h).2) _)]
  simp only [lowKernel, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, sum_eq_single a]
  · have hh := P.coordinates.unit a
    rw [show ∑ z ∈ M.whole, P.vec a x * P.vec a z * (P.vec a z * P.vec a y) =
      (∑ z ∈ M.whole, P.vec a z ^ 2) * (P.vec a x * P.vec a y) from by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring, hh, one_mul]
  · intro c _ hc
    rw [show ∑ z ∈ M.whole, P.vec a x * P.vec a z * (P.vec c z * P.vec c y) =
      (∑ z ∈ M.whole, P.vec a z * P.vec c z) * (P.vec a x * P.vec c y) from by
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring, P.coordinates.orthogonal _ _ hc.symm, zero_mul]
  · simp

theorem matrix_size (hS : M.whole ⊆ S) :
    ∑ x : ↥S, ∑ y : ↥S, P.matrix S x y ^ 2 = (Fintype.card P.Index : ℝ) := by
  have ht (x : ↥S) : ∑ y : ↥S, P.matrix S x y ^ 2 = P.matrix S x x := by
    refine Eq.trans ?_ (P.matrix_square hS x x)
    exact sum_congr rfl fun y _ => by rw [sq, matrix, matrix, P.kernel_symm y.val x.val]
  simp_rw [ht]
  simp only [matrix, lowKernel, ← sq]
  rw [sum_comm]
  have hu (a) : ∑ x : ↥S, P.vec a x ^ 2 = 1 := by
    rw [sum_coe_sort S (fun x => P.vec a x ^ 2),
      ← sum_subset hS (f := fun x => P.vec a x ^ 2)]
    · exact P.coordinates.unit a
    · intro x _ hx
      rw [show P.vec a x = 0 from by_contra fun h => hx (P.support_whole a h), zero_pow
        (by decide : 2 ≠ 0)]
  simp only [hu, sum_const, card_univ, nsmul_eq_mul, mul_one]

theorem complement_bound (hS : M.whole ⊆ S) :
    Bound (fun x y : ↥S => (if x = y then 1 else 0) - P.matrix S x y) 1 := by
  refine bound_of_image zero_le_one fun u => ?_
  let v (y : ↥S) := ∑ x, P.matrix S x y * u x
  have h (x : ↥S) : (∑ y, P.matrix S x y * v y) = v x := by
    simp only [v, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    simp_rw [← mul_assoc]
    rw [← sum_mul]
    refine congrArg (· * u z) (Eq.trans ?_ (P.matrix_square hS z x))
    refine sum_congr rfl fun y _ => ?_
    rw [matrix, matrix, matrix, P.kernel_symm x.val y.val, mul_comm]
  have he : ∑ y, v y^2 = ∑ x, u x * v x := by
    calc
      _ = ∑ y, ∑ x, P.matrix S x y * u x * v y := by
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_mul, sq]
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => by
          simp_rw [mul_right_comm (P.matrix S x _) (u x)]
          rw [← sum_mul, h x, mul_comm]
  simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ,
    ite_true]
  change size (fun x => u x - v x) ≤ size u
  refine Real.sqrt_le_sqrt ?_
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
  rw [← he]
  linarith [show 0 ≤ ∑ x, v x ^ 2 from sum_nonneg fun _ _ => sq_nonneg _]

end Basis

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
