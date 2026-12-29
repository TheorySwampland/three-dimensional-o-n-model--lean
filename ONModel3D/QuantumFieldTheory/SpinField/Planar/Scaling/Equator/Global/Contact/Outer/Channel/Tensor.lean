module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Definition

/-! Pair the two finite Kraus lists in a single indexing of the tensor channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open scoped Kronecker

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

omit [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C] in
private theorem block_sum {m n : ℕ} (X : Fin m → Matrix A A ℝ) (Y : Fin n → Matrix C C ℝ) :
    (∑ i, ∑ j, X i ⊗ₖ Y j) = (∑ i, X i) ⊗ₖ (∑ j, Y j) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

def pairIndex (m n : ℕ) := (Fintype.equivFin (Fin m × Fin n)).symm

private theorem enumerate {m n : ℕ} {E : Type*} [AddCommMonoid E] (F : Fin m → Fin n → E) :
    (∑ i, F ((pairIndex m n i).1) ((pairIndex m n i).2)) = ∑ j, ∑ k, F j k := by
  rw [← Fintype.sum_prod_type' F]
  exact (pairIndex m n).sum_comp (Function.uncurry F)

def tensor (c : Channel A B) (d : Channel C D) : Channel (A × C) (B × D) where
  n := Fintype.card (Fin c.n × Fin d.n)
  op i := c.op (pairIndex c.n d.n i).1 ⊗ₖ d.op (pairIndex c.n d.n i).2
  total := by
    rw [enumerate (fun i j => (c.op i ⊗ₖ d.op j)ᵀ * (c.op i ⊗ₖ d.op j))]
    simp only [← kroneckerMap_transpose,← mul_kronecker_mul,block_sum,c.total,d.total,one_kronecker_one]

theorem pull_tensor (c : Channel A B) (d : Channel C D) (x : Matrix B B ℝ) (y : Matrix D D ℝ) :
    (c.tensor d).pull (x ⊗ₖ y) = c.pull x ⊗ₖ d.pull y := by
  unfold pull
  change (∑ i, (c.op (pairIndex c.n d.n i).1 ⊗ₖ d.op (pairIndex c.n d.n i).2)ᵀ * (x ⊗ₖ y) *
    (c.op (pairIndex c.n d.n i).1 ⊗ₖ d.op (pairIndex c.n d.n i).2)) = _
  rw [enumerate (fun i j => (c.op i ⊗ₖ d.op j)ᵀ * (x ⊗ₖ y) * (c.op i ⊗ₖ d.op j))]
  simp only [← kroneckerMap_transpose,← mul_kronecker_mul,block_sum]

theorem map_tensor (c : Channel A B) (d : Channel C D) (ρ : Matrix A A ℝ) (σ : Matrix C C ℝ) :
    (c.tensor d).map (ρ ⊗ₖ σ) = c.map ρ ⊗ₖ d.map σ := by
  unfold map
  change (∑ i, (c.op (pairIndex c.n d.n i).1 ⊗ₖ d.op (pairIndex c.n d.n i).2) * (ρ ⊗ₖ σ) *
    (c.op (pairIndex c.n d.n i).1 ⊗ₖ d.op (pairIndex c.n d.n i).2)ᵀ) = _
  rw [enumerate (fun i j => (c.op i ⊗ₖ d.op j) * (ρ ⊗ₖ σ) * (c.op i ⊗ₖ d.op j)ᵀ)]
  simp only [← kroneckerMap_transpose,← mul_kronecker_mul,block_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
