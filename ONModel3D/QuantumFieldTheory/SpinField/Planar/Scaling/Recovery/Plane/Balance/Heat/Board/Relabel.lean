module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Modes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Spectrum
import UniqueCFT.Entropy.SSA.Trace

/-! Relabel both halves of the active legs by one equivalence. The
same heat coefficients work without a change of normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem Board.nuclear_submatrix_le (e : I ≃ J) (A : Matrix J J ℝ) :
    nuclear (A.submatrix e e) ≤ nuclear A := by
  obtain ⟨Z,hZ,h⟩ := trace_attain (A.submatrix e e)
  have hl : ‖Matrix.reindex e e Z‖ ≤ 1 :=
    (Board.Layer.norm_reindex e _).trans_le hZ
  have he : (A.submatrix e e * Z).trace = (A * Matrix.reindex e e Z).trace := by
    rw [← UniqueCFT.Entropy.trace_reindex e (A.submatrix e e * Z),Matrix.reindex_apply,
      ← Matrix.submatrix_mul_equiv _ _ _ e.symm,Matrix.submatrix_submatrix]
    have hh : (A.submatrix (e ∘ e.symm) (e ∘ e.symm)) = A := by
      ext
      simp
    rw [hh]
    rfl
  rw [← h,he]
  exact (le_abs_self _).trans (trace_test _ _ hl)

theorem Modes.relabel {P : Matrix (J × J) (J × J) ℝ} {C r s ε : ℝ}
    (h : Modes P C r s ε) (e : I ≃ J) :
    Modes (P.submatrix (e.prodCongr e) (e.prodCongr e)) C r s ε := by
  obtain ⟨K,_,X,α,rfl,ha,hx,hs⟩ := h
  refine ⟨K,_,fun k => (X k).submatrix e e,α,?_,ha,
    fun k => (Board.nuclear_submatrix_le e _).trans (hx k),hs⟩
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [submatrix_apply,Equiv.prodCongr_apply,reflected,Matrix.sum_apply,kronecker_apply,
    factor,Matrix.smul_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat
