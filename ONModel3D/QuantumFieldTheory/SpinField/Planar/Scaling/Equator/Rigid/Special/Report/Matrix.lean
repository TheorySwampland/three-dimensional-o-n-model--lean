module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Entry

/-! The symmetric traceless entry basis transforms as a rank-two tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open QFTInfra.Foundation Stress Stress.Fixed.Construction.Mesh Matrix

theorem entry_symm (i j : Fin 3) : Grid.entry i j = Grid.entry j i := by
  unfold Grid.entry
  simp only [add_comm, eq_comm (a := i)]

theorem entry_sum : ∑ i, Grid.entry i i = 0 := by
  ext a b
  simp [Grid.entry, Matrix.sum_apply, single_apply, ite_and, Matrix.one_apply, Finset.sum_add_distrib]
  split_ifs <;> norm_num

private theorem weighted_entry (u v : Fin 3 → ℝ) (a b : Fin 3) :
    (∑ i, u i • ∑ j, v j • Grid.entry i j) a b =
      (1/2:ℝ) * (u a * v b + u b * v a) -
      (∑ i, u i * v i) * ((1/3:ℝ) * (1 : Tensor) a b) := by
  simp only [Grid.entry, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.add_apply, single_apply, ite_and, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_mul]
  simp only [mul_assoc]
  ring

theorem entry_turn {Q : Tensor} (hQ : Qᵀ * Q = 1) (i j : Fin 3) :
    Q * Grid.entry i j * Qᵀ = ∑ a, Q a i • ∑ b, Q b j • Grid.entry a b := by
  have h (i j : Fin 3) : ∑ a, Q a i * Q a j = (1 : Tensor) i j := congrFun (congrFun hQ i) j
  have hh : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  ext a b
  rw [weighted_entry, h, Matrix.one_apply, Grid.entry, mul_sub, sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hh, mul_add,
    add_mul]
  simp [Matrix.mul_apply, single_apply, ite_and, ite_mul, mul_ite]
  split_ifs <;> simp only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
end
