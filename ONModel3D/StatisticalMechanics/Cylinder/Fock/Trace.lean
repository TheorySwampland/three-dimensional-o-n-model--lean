module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Table
public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Similarity
import Mathlib.Tactic

/-! The coefficient table is a basis of the symmetric tensor model and diagonalizes each diagonal action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

variable {N d : ℕ+} {a : Occupation} {g : H N}

def coordinates (N : ℕ+) (a : Occupation) :
    symmetric (Axis N) a ≃ₗ[ℂ] (Table (Axis N) a → ℂ) where
  toFun v c := v.val (Function.surjInv (tabulate_surjective _ _) c)
  invFun f := ⟨fun i => f (tabulate i), fun π hπ i => congrArg f (tabulate_permute i π hπ)⟩
  left_inv v := Subtype.ext (funext fun _ => tabulate_same v (Function.surjInv_eq _ _))
  right_inv f := funext fun _ => congrArg f (Function.surjInv_eq _ _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinates_at (v : symmetric (Axis N) a) (i : Slot a → Axis N) :
    coordinates N a v (tabulate i) = v.val i :=
  tabulate_same v (Function.surjInv_eq _ _)

theorem dimension (N : ℕ+) (a : Occupation) :
    Module.finrank ℂ (polarization N a) = Fintype.card (Table (Axis N) a) :=
  ((compress N a).trans (coordinates N a)).finrank_eq.trans (Module.finrank_pi ℂ)

theorem diagonal_apply (z : Axis N → ℂ) (v : Table (Axis N) a → ℂ) (c : Table (Axis N) a) :
    (coordinates N a).conj (power a (Matrix.diagonal z)) v c =
      (∏ k, ∏ r, z r ^ (c k).qty r) * v c := by
  obtain ⟨i, rfl⟩ := tabulate_surjective _ _ c
  rw [LinearEquiv.conj_apply_apply, coordinates_at, power_diagonal, tabulate_weight,
    ← coordinates_at, LinearEquiv.apply_symm_apply]

theorem trace_of_diagonal {X : Type} [Fintype X] (T : Module.End ℂ (X → ℂ)) (b : X → ℂ)
    (h : ∀ v i, T v i = b i * v i) : LinearMap.trace ℂ _ T = ∑ i, b i := by
  classical
  simp only [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ X), Matrix.trace, Matrix.diag_apply,
    LinearMap.toMatrix_apply, Pi.basisFun_repr, h, Pi.basisFun_apply, Pi.single_eq_same, mul_one]

theorem table_trace (a : Occupation) (z : Axis N → ℂ) :
    LinearMap.trace ℂ _ (power a (Matrix.diagonal z)) =
      ∑ c : Table (Axis N) a, ∏ k, ∏ r, z r ^ (c k).qty r := by
  rw [← LinearMap.trace_conj' _ (coordinates N a)]
  exact trace_of_diagonal _ _ (diagonal_apply z)

theorem character_table {z : Axis N → ℂ} {P Q : Matrix (Axis N) (Axis N) ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (h : W g * P = P * Matrix.diagonal z)
    (a : Occupation) :
    character a g = ∑ c : Table (Axis N) a, ∏ k, ∏ r, z r ^ (c k).qty r := by
  rw [character_eq, trace_diagonal hPQ hQP h, table_trace]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end
