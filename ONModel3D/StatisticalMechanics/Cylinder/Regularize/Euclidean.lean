module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Result
import Mathlib.Tactic

/-! The polarization representation is originally defined in ordinary
function coordinates. Equip its image in Euclidean coordinates with
the inherited Hilbert norm. The tensor action is then unitary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize

open Restriction
open scoped Matrix InnerProductSpace ComplexConjugate

variable {N : ℕ+} {a : Occupation}

def frame (a : Occupation) (g : GroupO N) :
    Matrix (Slot a → Fin N) (Slot a → Fin N) ℂ :=
  Matrix.of (Degree.entry g)

theorem frame_mul (a : Occupation) (g h : GroupO N) :
    frame a (g*h) = frame a g * frame a h :=
  Matrix.ext fun i j => Degree.entry_mul g h i j

theorem frame_one (N : ℕ+) (a : Occupation) : frame a (1 : GroupO N) = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.one_apply]
  exact Degree.entry_one i j

theorem frame_unitary (a : Occupation) (g : GroupO N) :
    (frame a g)ᴴ * frame a g = 1 := by
  have he : (frame a g)ᴴ = frame a g⁻¹ := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.conjTranspose_apply, frame, Matrix.of_apply, Degree.entry,
      star_prod, Complex.star_def, Complex.conj_ofReal]
    rfl
  rw [he, ← frame_mul, inv_mul_cancel, frame_one]

theorem frame_norm (a : Occupation) (g : GroupO N) :
    ∀ x, ‖(frame a g).toEuclideanLin x‖ = ‖x‖ := by
  apply (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) _).mpr
  intro x y
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1
  apply PiLp.ext
  intro i
  change ((frame a g)ᴴ *ᵥ frame a g *ᵥ (fun j => y j)) i = y i
  rw [Matrix.mulVec_mulVec, frame_unitary, Matrix.one_mulVec]

def lift (N : ℕ+) (a : Occupation) :
    Tensor N (Slot a) ≃ₗ[ℂ] EuclideanSpace ℂ (Slot a → Fin N) :=
  (WithLp.linearEquiv 2 ℂ (Tensor N (Slot a))).symm

def fiber (N : ℕ+) (a : Occupation) :
    Submodule ℂ (EuclideanSpace ℂ (Slot a → Fin N)) :=
  (polarization N a).map (lift N a).toLinearMap

def iso (N : ℕ+) (a : Occupation) :
    polarization N a ≃ₗ[ℂ] fiber N a :=
  (lift N a).submoduleMap (polarization N a)

theorem iso_norm (g : H N) (v : polarization N a) :
    ‖iso N a (Fock.V N a g v)‖ = ‖iso N a v‖ :=
  frame_norm a g.val (lift N a v.val)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize
end
