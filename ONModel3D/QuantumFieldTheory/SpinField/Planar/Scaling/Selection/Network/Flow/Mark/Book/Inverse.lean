module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Matrix

/-! The inverse in the unit coordinates is the inverse for every wall matrix. The statement applies to every chain and every integer level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book

open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (b : Book κ) (L : Space J →ₗ[J] J)

variable [Fintype κ] (D : Module.End J (κ → J)) (F : Frame κ)

variable {F b L} {s : Diagram.Shape}

open Matrix

variable [dk : DecidableEq κ]

omit [Algebra ℝ J] in
theorem entry_mul (U V : Module.End J (κ → J)) (h : ∀ y, U (V y) = y) :
    Matrix.of (entry U) * Matrix.of (entry V) = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  have he := congrFun (h (Pi.single j 1)) i
  rw [apply_entry,Pi.single_apply] at he
  simp only [Matrix.of_apply,entry,eq_comm] at he ⊢
  have hd : dk = (fun i j => Classical.propDecidable (i = j)) := Subsingleton.elim _ _
  rw [hd] at he ⊢
  exact he

variable (F L)

theorem matrix (he : F.ends = b.ends) (hd : ∀ y, gram F L (D y) = y)
    (hc : Similar L) (x : Diagram.Data s) (i : Diagram.Chain s) (m : ℕ) :
    b.matrixAt L F x i m * Matrix.of (entry D) = 1 := by
  have h : b.matrixAt L F x i m = Matrix.of (entry (gram F L)) := by
    ext k l
    rw [matrixAt_apply,gram_entry_at he hc,Matrix.of_apply]
  rw [h,entry_mul _ _ hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book
end
