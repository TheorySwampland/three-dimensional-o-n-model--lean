module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cauchy
import Mathlib.Tactic.Ring

/-! Pairing rules for real changes of basis on a family of matrices. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Matrix
open scoped Kronecker

@[expose] def paired {I S : Type*} [Fintype I] [Fintype S] (W : Matrix S S ℝ) (M : S → Matrix I I ℂ) :
    Matrix (I × I) (I × I) ℂ :=
  ∑ a, ∑ b, (W a b : ℂ) • (M a ⊗ₖ (M b).map (starRingEnd ℂ))

namespace Weighted

@[expose] def mix {I S : Type*} [Fintype S] (Q : Matrix S S ℝ) (M : S → Matrix I I ℂ) (c : S) :
    Matrix I I ℂ :=
  ∑ a, (Q c a : ℂ) • M a

theorem mix_conj {I S : Type*} [Fintype S] (Q : Matrix S S ℝ) (M : S → Matrix I I ℂ) (c : S) :
    (mix Q M c).map (starRingEnd ℂ) = mix Q (fun a => (M a).map (starRingEnd ℂ)) c := by
  ext i j
  simp only [mix, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [map_sum, map_mul, Complex.conj_ofReal]

theorem cross_mix {I J S : Type*} [Fintype S] (Q R : Matrix S S ℝ)
    (M : S → Matrix I I ℂ) (N : S → Matrix J J ℂ) :
    (∑ k, mix Q M k ⊗ₖ mix R N k) =
      ∑ a, ∑ b, ((Qᵀ*R) a b : ℂ) • (M a ⊗ₖ N b) := by
  ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  simp only [mix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  calc
    _ = ∑ k, ∑ a, ∑ b, ((Q k a : ℂ)*(R k b : ℂ))*(M a i₁ j₁*N b i₂ j₂) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a, ∑ b, ∑ k, ((Q k a : ℂ)*(R k b : ℂ))*(M a i₁ j₁*N b i₂ j₂) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]

end Weighted

theorem paired_eq {I S : Type*} [Fintype I] [Fintype S] (Q : Matrix S S ℝ) (M : S → Matrix I I ℂ) :
    paired (Qᵀ*Q) M =
      ∑ k, (∑ a, (Q k a : ℂ) • M a) ⊗ₖ ((∑ b, (Q k b : ℂ) • M b).map (starRingEnd ℂ)) := by
  change paired (Qᵀ*Q) M =
    ∑ k, Weighted.mix Q M k ⊗ₖ (Weighted.mix Q M k).map (starRingEnd ℂ)
  simp only [Weighted.mix_conj]
  exact (Weighted.cross_mix Q Q M (fun b => (M b).map (starRingEnd ℂ))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
