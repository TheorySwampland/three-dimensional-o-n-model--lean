module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Table

/-! Each half of the normalization table has its own weight. The signed
coordinate changes preserve these two blocks and their common scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry

open UniqueCFT.Report (Law)

open Layer.Match

variable {I J A : Type}

def joined (p : Signed I) (q : Signed J) : Signed (I ⊕ J) :=
  ⟨Equiv.sumCongr p.perm q.perm,Sum.elim p.flip q.flip⟩

variable [Fintype I] [Fintype J] [Fintype A]

theorem scale_eq (p : Signed I) (q : Signed (J × Fin 2)) (t : ℝ)
    (x : Normalize.Slot I J → ℝ) :
    Normalize.scale t ((joined p q).vector x) = Normalize.scale t x := by
  unfold Normalize.scale Normalize.size
  have hw (i : Normalize.Slot I J) :
      Normalize.weight I J t ((joined p q).perm i) = Normalize.weight I J t i := by
    cases i <;> rfl
  rw [← Equiv.sum_comp (joined p q).perm
    (fun i => Normalize.weight I J t i * x i ^ 2)]
  simp only [Signed.vector_apply,mul_pow,Signed.sign_sq,one_mul,hw]

theorem read_eq (p : Signed I) (q : Signed (J × Fin 2)) (t : ℝ)
    (x : Normalize.Slot I J → ℝ) :
    Normalize.read t ((joined p q).vector x) = p.vector (Normalize.read t x) := by
  funext i
  rw [Signed.vector_apply,Normalize.read,scale_eq]
  rw [Normalize.main,Signed.vector_apply]
  change p.sign i * x (Sum.inl (p.perm i)) / _ = _
  rw [mul_div_assoc]
  rfl

theorem normalize {p : Signed I} {R : (I → ℝ) → Law A} {v : Equiv.Perm A}
    (h : p.Compatible R v) (q : Signed (J × Fin 2)) (t : ℝ) :
    (joined p q).Compatible (Normalize.table J t R) v := by
  intro x a
  rw [Normalize.table,Normalize.table,read_eq]
  exact h _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
end
