module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Block
import Mathlib.Tactic.Abel

/-! The top and bottom rows of the delayed exterior equation. The feedback through a bridge advances one step farther than the corresponding empty crown. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Network Matrix Finset
open scoped Matrix Classical

variable {κ J : Type} [Fintype κ] [CommRing J]

def raised (y : κ → J) : κ ⊕ Fin 1 → J := Sum.elim y 0

def upper (P : Matrix κ κ J) : Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) J :=
  (fromBlocks P 0 0 0)ᵀ

def lower (B : Matrix κ (Fin 1) J) : Matrix (κ ⊕ Fin 1) (κ ⊕ Fin 1) J :=
  (fromBlocks 0 (-B) 0 0)ᵀ

theorem upper_step (P : Matrix κ κ J) (u v : κ → J) :
    upper P *ᵥ (raised u - raised v) = raised (u ᵥ* P - v ᵥ* P) := by
  have hl : (raised u - raised v) ∘ Sum.inl = u - v := rfl
  rw [upper,mulVec_transpose,vecMul_fromBlocks,hl,vecMul_zero,vecMul_zero,vecMul_zero,
    add_zero,add_zero,sub_vecMul]
  rfl

theorem lower_step (B : Matrix κ (Fin 1) J) (u v : κ → J) :
    lower B *ᵥ (raised u - raised v) = Sum.elim (0 : κ → J) (v ᵥ* B - u ᵥ* B) := by
  have hl : (raised u - raised v) ∘ Sum.inl = u - v := rfl
  rw [lower,mulVec_transpose,vecMul_fromBlocks,hl,vecMul_zero,vecMul_zero,vecMul_zero,
    add_zero,add_zero,vecMul_neg,sub_vecMul,neg_sub]

variable [DecidableEq κ]

theorem at_zero (P : Matrix κ κ J) (B : Matrix κ (Fin 1) J) (N : Matrix (Fin 1) κ J)
    (u : κ → J) :
    (Network.Flow.Joint.Density.Block.bordered P B N)ᵀ *ᵥ raised u =
      Sum.elim (u - u ᵥ* P) (u ᵥ* B) := by
  have hl : raised u ∘ Sum.inl = u := rfl
  have hr : raised u ∘ Sum.inr = 0 := rfl
  rw [Network.Flow.Joint.Density.Block.bordered,mulVec_transpose,vecMul_fromBlocks,
    hl,hr,zero_vecMul,zero_vecMul,add_zero,add_zero,vecMul_sub,vecMul_one]

set_option maxHeartbeats 1200000 in
theorem finite (P : ℕ → Matrix κ κ J) (B : ℕ → Matrix κ (Fin 1) J)
    (N : Matrix (Fin 1) κ J) (Y : ℤ → κ → J) (k n : ℕ) :
    (Network.Flow.Joint.Density.Block.bordered (∑ j ∈ range n, P j)
      (∑ j ∈ range n, B j) N)ᵀ *ᵥ raised (Y 0) -
      ∑ j ∈ range n,
        (upper (P j) *ᵥ (raised (Y ((k*(j+1):ℕ):ℤ)) - raised (Y 0)) +
         lower (B j) *ᵥ (raised (Y ((k*j:ℕ):ℤ)) - raised (Y 0))) =
      Sum.elim (Y 0 - ∑ j ∈ range n, Y ((k*(j+1):ℕ):ℤ) ᵥ* P j)
        (∑ j ∈ range n, Y ((k*j:ℕ):ℤ) ᵥ* B j) := by
  rw [at_zero,vecMul_sum,vecMul_sum]
  simp_rw [upper_step,lower_step]
  funext i
  cases i <;>
    simp only [raised,Pi.sub_apply,Pi.add_apply,Pi.zero_apply,
      Sum.elim_inl,Sum.elim_inr,Finset.sum_apply,zero_add,add_zero,Finset.sum_sub_distrib] <;>
    abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
