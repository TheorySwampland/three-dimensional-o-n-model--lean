module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Border
public import Mathlib.Data.Matrix.Block

/-! Separate the physical columns of a bordered inverse from its normalization rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Matrix
open scoped Matrix Classical

namespace Block

variable {κ ι J : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] [CommRing J]
    {P : Matrix κ κ J} {B : Matrix κ ι J} {N : Matrix ι κ J}
    {K : Matrix (κ ⊕ ι) (κ ⊕ ι) J}

def bordered (P : Matrix κ κ J) (B : Matrix κ ι J) (N : Matrix ι κ J) :
    Matrix (κ ⊕ ι) (κ ⊕ ι) J := fromBlocks (1-P) B N 0

def solve (K : Matrix (κ ⊕ ι) (κ ⊕ ι) J) (u : κ → J) :=
  K *ᵥ Sum.elim u (0 : ι → J)

def top (K : Matrix (κ ⊕ ι) (κ ⊕ ι) J) : Matrix κ κ J := K.submatrix Sum.inl Sum.inl

omit [DecidableEq κ] [DecidableEq ι] in
theorem top_apply (u : κ → J) :
    solve K u ∘ Sum.inl = top K *ᵥ u := by
  funext i
  simp only [solve,Function.comp_apply,mulVec,dotProduct,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
  rfl

omit [DecidableEq κ] [DecidableEq ι] in
theorem solve_apply (u : κ → J) (i : κ ⊕ ι) :
    solve K u i = ∑ j, K i (.inl j) * u j := by
  simp only [solve,mulVec,dotProduct,Fintype.sum_sum_type,
    Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]

omit [DecidableEq ι] in
theorem act (x : κ → J) (y : ι → J) :
    bordered P B N *ᵥ Sum.elim x y = Sum.elim (x - P *ᵥ x + B *ᵥ y) (N *ᵥ x) := by
  rw [bordered,fromBlocks_mulVec,sub_mulVec,one_mulVec,zero_mulVec,add_zero]
  rfl

variable (hk : K * bordered P B N = 1)
include hk

theorem recover {u x : κ → J} {y : ι → J}
    (h : x - P *ᵥ x + B *ᵥ y = u) (hn : N *ᵥ x = 0) :
    solve K u = Sum.elim x y := by
  rw [solve,← h,← hn,← act,mulVec_mulVec,hk,one_mulVec]

theorem equation (u : κ → J) :
    top K *ᵥ u - P *ᵥ (top K *ᵥ u) + B *ᵥ (solve K u ∘ Sum.inr) = u := by
  have he : bordered P B N *ᵥ (solve K u) = Sum.elim u (0 : ι → J) := by
    rw [solve,mulVec_mulVec,mul_eq_one_comm.mp hk,one_mulVec]
  rw [bordered,fromBlocks_mulVec,sub_mulVec,one_mulVec,top_apply] at he
  exact funext fun i => congrFun he (.inl i)

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
