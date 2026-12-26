module

public import ONModel3D.StatisticalMechanics.Cylinder.Regularize.Euclidean
import Mathlib.Tactic

/-! A unitary realization of each Fock character, with an orthonormal
expansion whose number of terms is exactly its dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize

open Restriction
open scoped InnerProductSpace

variable {N : ℕ+} {a : Occupation}

abbrev Index (N : ℕ+) (a : Occupation) := Fin (Module.finrank ℂ (fiber N a))

abbrev Space (N : ℕ+) (a : Occupation) := EuclideanSpace ℂ (Index N a)

def coords (N : ℕ+) (a : Occupation) : polarization N a ≃ₗ[ℂ] Space N a :=
  (iso N a).trans (stdOrthonormalBasis ℂ (fiber N a)).repr.toLinearEquiv

theorem coords_norm (v : polarization N a) : ‖coords N a v‖ = ‖iso N a v‖ :=
  (stdOrthonormalBasis ℂ (fiber N a)).repr.norm_map _

def action (N : ℕ+) (a : Occupation) : Representation ℂ (H N) (Space N a) :=
  ((coords N a).conjAlgEquiv ℂ).toMonoidHom.comp (Fock.V N a)

theorem action_apply (g : H N) (v : Space N a) :
    action N a g v = coords N a (Fock.V N a g ((coords N a).symm v)) := rfl

theorem action_norm (g : H N) (v : Space N a) :
    ‖action N a g v‖ = ‖v‖ := by
  rw [action_apply, coords_norm, iso_norm, ← coords_norm, LinearEquiv.apply_symm_apply]

theorem action_continuous (v : Space N a) : Continuous (fun g => action N a g v) :=
  (coords N a).toLinearMap.continuous_of_finiteDimensional.comp
    (Fock.continuous_V ((coords N a).symm v))

theorem trace_action (a : Occupation) (g : H N) :
    LinearMap.trace ℂ _ (action N a g) = Fock.character a g :=
  LinearMap.trace_conj' (Fock.V N a g) (coords N a)

def basis (N : ℕ+) (a : Occupation) : OrthonormalBasis (Index N a) ℂ (Space N a) :=
  EuclideanSpace.basisFun (Index N a) ℂ

theorem card (N : ℕ+) (a : Occupation) :
    Fintype.card (Index N a) = Module.finrank ℂ (polarization N a) :=
  (Fintype.card_fin _).trans (iso N a).finrank_eq.symm

theorem basis_norm (i : Index N a) : ‖basis N a i‖ = 1 :=
  (basis N a).orthonormal.norm_eq_one i

def entry (i : Index N a) (g : H N) : ℂ :=
  ⟪basis N a i, action N a g (basis N a i)⟫_ℂ

theorem entry_continuous (i : Index N a) : Continuous (entry i) :=
  continuous_const.inner (action_continuous (basis N a i))

theorem character_expand (a : Occupation) (g : H N) :
    Fock.character a g = ∑ i : Index N a, entry i g := by
  rw [← trace_action, LinearMap.trace_eq_matrix_trace ℂ (basis N a).toBasis, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ =>
    LinearMap.toMatrixOrthonormal_apply_apply (basis N a) _ i i

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize
end
