module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Uniform.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Tail.Reset
import Mathlib.Tactic.Ring

/-! Compress a matrix to the range of the uniform insertion on its second factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty J]

def uniformInsert (I J : Type) [Fintype J] [DecidableEq I] : Matrix (I × J) I ℂ :=
  (Channel.Tail.uniformEmbedding I J).map Complex.ofReal

theorem uniformInsert_gram : (uniformInsert I J)ᴴ * uniformInsert I J = 1 := by
  let W := Channel.Tail.uniformEmbedding I J
  have h := (Channel.Tail.attachUniform I J).total
  change (∑ _ : Fin 1, Wᵀ * W) = 1 at h
  rw [Fin.sum_univ_one] at h
  change (W.map Complex.ofRealHom)ᴴ * W.map Complex.ofRealHom = 1
  have ht : (W.map Complex.ofRealHom)ᴴ = Wᵀ.map Complex.ofRealHom := by
    ext i j
    simp
  rw [ht,← Matrix.map_mul (f := Complex.ofRealHom),h]
  ext i j
  simp only [Matrix.map_apply,Matrix.one_apply]
  split_ifs <;> simp

omit [DecidableEq J] [Nonempty J] in
theorem uniformInsert_sandwich (T : Matrix I I ℂ) :
    uniformInsert I J * T * (uniformInsert I J)ᴴ = T ⊗ₖ uniformProject J := by
  let W := uniformInsert I J
  let c := Real.sqrt ((Fintype.card J : ℝ)⁻¹)
  have hw (x : I × J) (i : I) : W x i = if x.1 = i then (c : ℂ) else 0 := by
    change Complex.ofReal (if x.1 = i then c else 0) = _
    split_ifs <;> simp
  have hc : (c : ℂ) * (c : ℂ) = (Fintype.card J : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _)),
      Complex.ofReal_inv,Complex.ofReal_natCast]
  have hl (x : I × J) (i : I) : (W * T) x i = (c : ℂ) * T x.1 i := by
    simp [Matrix.mul_apply,hw,ite_mul,eq_comm]
  change W * T * Wᴴ = _
  ext ⟨i,j⟩ ⟨i',j'⟩
  have hstar (x : I × J) (k : I) : Wᴴ k x = W x k := by
    rw [Matrix.conjTranspose_apply,hw]
    split_ifs <;> simp
  rw [Matrix.mul_apply]
  simp only [hl,hstar,hw,Matrix.kronecker_apply,uniformProject_apply]
  calc
    _ = (c : ℂ) * T i i' * (c : ℂ) := by simp [mul_ite]
    _ = _ := by rw [mul_comm (c : ℂ),mul_assoc,hc]

def uniformCompression (X : Matrix (I × J) (I × J) ℂ) : Matrix I I ℂ :=
  (uniformInsert I J)ᴴ * X * uniformInsert I J

theorem norm_uniformInsert_le : ‖uniformInsert I J‖ ≤ 1 := by
  have hg : ‖uniformInsert I J‖ * ‖uniformInsert I J‖ ≤ 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self,uniformInsert_gram,← diagonal_one,l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => norm_one.le
  by_contra! h
  have hh := mul_lt_mul_of_pos_right h (zero_lt_one.trans h)
  exact (not_lt_of_ge hg) (h.trans (by simpa only [one_mul] using hh))

theorem norm_uniformCompression_le (X : Matrix (I × J) (I × J) ℂ) :
    ‖uniformCompression X‖ ≤ ‖X‖ := by
  let W := uniformInsert I J
  have hW : ‖W‖ ≤ 1 := norm_uniformInsert_le
  change ‖Wᴴ * X * W‖ ≤ ‖X‖
  calc
    _ ≤ ‖Wᴴ * X‖ * ‖W‖ := l2_opNorm_mul _ _
    _ ≤ ‖Wᴴ * X‖ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hW (norm_nonneg _)
    _ ≤ ‖Wᴴ‖ * ‖X‖ := l2_opNorm_mul _ _
    _ ≤ ‖X‖ := by
      rw [l2_opNorm_conjTranspose]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hW (norm_nonneg X)

omit [Nonempty J] in
theorem uniformCompression_project (X : Matrix (I × J) (I × J) ℂ) :
    ((1 : Matrix I I ℂ) ⊗ₖ uniformProject J) * X *
        ((1 : Matrix I I ℂ) ⊗ₖ uniformProject J) =
      ((1 : Matrix I I ℂ) ⊗ₖ uniformProject J) *
        (uniformCompression X ⊗ₖ (1 : Matrix J J ℂ)) := by
  let W := uniformInsert I J
  have hW : W * Wᴴ = (1 : Matrix I I ℂ) ⊗ₖ uniformProject J := by
    simpa only [Matrix.mul_one,W] using uniformInsert_sandwich (J := J) (1 : Matrix I I ℂ)
  calc
    _ = W * uniformCompression X * Wᴴ := by
      rw [← hW,uniformCompression]
      simp only [W,Matrix.mul_assoc]
    _ = uniformCompression X ⊗ₖ uniformProject J := uniformInsert_sandwich _
    _ = _ := by rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
