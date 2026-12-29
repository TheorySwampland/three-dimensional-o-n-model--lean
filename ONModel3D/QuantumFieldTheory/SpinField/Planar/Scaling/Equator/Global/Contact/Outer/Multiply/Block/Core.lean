module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! A test controlled by a classical ring acts on each ring block independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Matrix
open scoped Matrix.Norms.L2Operator

variable {X U : Type*} [DecidableEq U]

def controlled (L : U → Matrix X X ℂ) : Matrix (X × U) (X × U) ℂ :=
  blockDiagonal L

theorem controlled_apply (L : U → Matrix X X ℂ) (x y : X × U) :
    controlled L x y = if x.2 = y.2 then L x.2 x.1 y.1 else 0 :=
  blockDiagonal_apply _ _ _

@[simp]
theorem controlled_apply_same (L : U → Matrix X X ℂ) (u : U) (x y : X) :
    controlled L (x,u) (y,u) = L u x y :=
  blockDiagonal_apply_eq _ _ _ _

@[simp]
theorem controlled_star (L : U → Matrix X X ℂ) :
    controlled (fun u => star (L u)) = star (controlled L) :=
  (blockDiagonal_conjTranspose L).symm

@[simp]
theorem controlled_add (L T : U → Matrix X X ℂ) :
    controlled (fun u => L u + T u) = controlled L + controlled T :=
  blockDiagonal_add L T

@[simp]
theorem controlled_one [DecidableEq X] :
    controlled (fun _ : U => (1 : Matrix X X ℂ)) = 1 :=
  blockDiagonal_one

@[simp]
theorem controlled_diagonal [DecidableEq X] (f : U → X → ℂ) :
    controlled (fun u => diagonal (f u)) = diagonal (fun p => f p.2 p.1) :=
  blockDiagonal_diagonal f

@[simp]
theorem controlled_mul [Fintype X] [Fintype U] (L T : U → Matrix X X ℂ) :
    controlled (fun u => L u * T u) = controlled L * controlled T :=
  blockDiagonal_mul L T

theorem controlled_sum {I : Type*} (s : Finset I) (L : I → U → Matrix X X ℂ) :
    controlled (fun u => ∑ i ∈ s, L i u) = ∑ i ∈ s, controlled (L i) := by
  rw [show (fun u => ∑ i ∈ s, L i u) = ∑ i ∈ s, L i by
    funext u
    exact (Finset.sum_apply u s L).symm]
  exact map_sum (blockDiagonalAddMonoidHom X X U ℂ) L s

private def controlledHom [Fintype X] [DecidableEq X] [Fintype U] :
    (U → Matrix X X ℂ) →⋆ₙₐ[ℂ] Matrix (X × U) (X × U) ℂ where
  toFun := controlled
  map_zero' := blockDiagonal_zero
  map_add' := controlled_add
  map_smul' := blockDiagonal_smul
  map_mul' := controlled_mul
  map_star' := controlled_star

theorem controlled_norm_le [Fintype X] [DecidableEq X] [Fintype U]
    (L : U → Matrix X X ℂ) {K : ℝ} (hK : 0 ≤ K) (h : ∀ u, ‖L u‖ ≤ K) :
    ‖controlled L‖ ≤ K :=
  (NonUnitalStarAlgHom.norm_apply_le controlledHom L).trans
    ((pi_norm_le_iff_of_nonneg hK).mpr h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
