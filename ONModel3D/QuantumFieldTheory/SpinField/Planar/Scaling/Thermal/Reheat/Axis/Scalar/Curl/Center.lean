module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere.Action

/-! Translation and orthogonal covariance force the one-point
tensor to be scalar. The vanishing trace then centers it. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl

open QFTInfra.Foundation

theorem TensorLaw.centered {F : Entries} (h : TensorLaw F)
    (ht : ∀ i j, Sphere.Translates (fun n l y => F n l y i j))
    (l : Fin 0 → Fin 2) (y : Config 2 0) (x : Point 2) (i j : Fin 3) :
    F 0 l y i j x = 0 := by
  let T (a b : Fin 3) := F 0 l y a b 0
  have hi : Function.Injective (Fin.cons (0:Point 2) y) := by
    intro a b _
    exact Fin.ext (by omega)
  have he (B : Stress.Tensor) (hB : B.transpose * B = 1) (a b : Fin 3) :
      T a b = ∑ k, ∑ m, B a k * B b m * T k m := by
    have hh := h.turns l y 0 hi B hB a b
    rwa [Matrix.mulVec_zero,show B.mulVec ∘ y = y from Subsingleton.elim _ _] at hh
  have move := ht i j l y 0 hi x
  rw [zero_add,show (fun a => y a + x) = y from Subsingleton.elim _ _] at move
  dsimp only at move
  rw [move]
  change T i j = 0
  by_cases hij : i = j
  · subst j
    have hd (a : Fin 3) : T i i = T a a := by
      let e := Equiv.swap i a
      let B : Stress.Tensor := fun b c => if e b = c then 1 else 0
      have hB : B * B.transpose = 1 := by
        ext b c
        rw [Matrix.mul_apply,Matrix.one_apply]
        simp only [B,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
        change (if e c = e b then (1:ℝ) else 0) = _
        exact if_congr (e.injective.eq_iff.trans eq_comm) rfl rfl
      have hh := he B (mul_eq_one_comm.mp hB) i i
      simpa only [B,e,Equiv.swap_apply_left,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
        Finset.mem_univ,ite_true,mul_ite,mul_one,mul_zero] using hh
    have hz : ∑ a, T a a = 0 := h.trace l _ _ hi
    rw [Finset.sum_congr rfl (fun a _ => (hd a).symm)] at hz
    simpa using hz
  let s (k : Fin 3) : ℝ := if k = i then -1 else 1
  have hB : (Matrix.diagonal s).transpose * Matrix.diagonal s = 1 := by
    have hs (k) : s k * s k = 1 := by unfold s; split <;> norm_num
    rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
    simp only [hs,Matrix.diagonal_one]
  have hh := he _ hB i j
  have he' : T i j = -T i j := by
    simpa [Matrix.diagonal_apply,s,Ne.symm hij,ite_mul,mul_ite] using hh
  linarith only [he']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl
