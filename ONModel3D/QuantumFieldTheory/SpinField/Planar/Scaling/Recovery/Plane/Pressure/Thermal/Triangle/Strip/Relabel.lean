module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Spectrum

/-! Relabeling the matrix family preserves both the reflected transfer norm
and every ordered interval matrix element. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle

open Balance (reflected)
open Balance.Heat.Board
open scoped Kronecker Matrix.Norms.L2Operator

variable {I J I' J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
    (f : I ≃ I') (v : J ≃ J') (A : I → Matrix J J ℝ) (B : I' → Matrix J' J' ℝ)

theorem reflected_norm_eq [Fintype I] [Fintype I']
    (h : ∀ x i j, A x i j = B (f x) (v i) (v j)) :
    ‖reflected A‖ = ‖reflected B‖ := by
  have he : reflected A = Matrix.reindex (v.prodCongr v).symm (v.prodCongr v).symm (reflected B) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [reflected,Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,
      Equiv.prodCongr_apply,Matrix.sum_apply,Matrix.kronecker_apply]
    refine Fintype.sum_equiv f _ _ fun x => ?_
    change A x a c * A x b d = B (f x) (v a) (v c) * B (f x) (v b) (v d)
    rw [h x a c,h x b d]
  rw [he,Layer.norm_reindex]

theorem interval_eq (h : ∀ x i j, A x i j = B (f x) (v i) (v j))
    (q : ℕ) (x : Fin q → I) (t u : J) :
    Time.interval A q x t u = Time.interval B q (f ∘ x) (v t) (v u) := by
  let R := Matrix.reindexAlgEquiv ℝ ℝ v.symm
  have hh (k : Fin q) : A (x k) = R (B ((f ∘ x) k)) :=
    Matrix.ext fun i j => h (x k) i j
  have he : Time.interval A q x = R (Time.interval B q (f ∘ x)) := by
    unfold Time.interval
    rw [map_list_prod,List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext hh))
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Triangle
end
