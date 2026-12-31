module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Mark

/-! Expanding the difference between two radial renewals at the first changed mark gives a finite scalar convolution on ordinary labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Perturb

open scoped RealInnerProductSpace
open Finset

variable {ι α : Type} [Fintype ι] {a b : ι → α} {W : α → α → ℝ}
    {r : ℝ} {ε : ι → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (A B : Cut.Mark E K) (x : α → E)

def Change (a b : ι → α) (ε : ι → ℝ) : Prop :=
  A.T = B.T ∧ ∀ y, A.f (A.g y) - B.f (B.g y) =
    ∑ j, (ε j * ⟪x (b j),y⟫) • x (a j)

theorem chain_step (n : ℕ) (y : E) : A.chain (n+1) y = A.rest (A.chain n y) := by
  rw [Cut.Mark.chain,pow_succ',mul_assoc]
  rfl

variable {A B x}

theorem Change.vector (h : Change A B x a b ε) (y : E) (n : ℕ) :
    B.chain n y = A.chain n y +
      ∑ k ∈ range n, A.chain k (∑ j, (ε j * ⟪x (b j),B.chain (n-1-k) y⟫) • x (a j)) := by
  induction n with
  | zero => simp only [Cut.Mark.chain_zero,h.1,range_zero,sum_empty,add_zero]
  | succ n ih =>
    have hs (z : E) : B.rest z = A.rest z + A.T (A.f (A.g z) - B.f (B.g z)) := by
      change B.T (z-B.f (B.g z)) = A.T (z-A.f (A.g z)) + _
      rw [← map_add,h.1,sub_add_sub_cancel]
    rw [chain_step B,hs,h.2,chain_step A,sum_range_succ',Nat.add_sub_cancel,Nat.sub_zero,
      Cut.Mark.chain_zero,← add_assoc]
    conv_lhs => arg 1; rw [ih,map_add,map_sum]
    refine congrArg (· + _) (congrArg (_ + ·) (sum_congr rfl ?_))
    intro k _
    rw [chain_step,show n-(k+1) = n-1-k by omega]

theorem Change.scalar (h : Change A B x a b ε) (s t : α) (n : ℕ) :
    ⟪x s,B.chain n (x t)⟫ = ⟪x s,A.chain n (x t)⟫ +
      ∑ k ∈ range n, ∑ j, ε j * ⟪x (b j),B.chain (n-1-k) (x t)⟫ *
        ⟪x s,A.chain k (x (a j))⟫ := by
  rw [h.vector (x t) n,inner_add_right,inner_sum]
  simp only [map_sum,map_smul,inner_sum,real_inner_smul_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Perturb
end
