module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Trace
import Mathlib.Tactic

/-! The character factors into complete homogeneous polynomials and is bounded by the occupation envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

variable {N d : ℕ+} {a : Occupation} {g : H N}

theorem character_one (N : ℕ+) (a : Occupation) :
    character a (1 : H N) = (Module.finrank ℂ (polarization N a) : ℂ) := by
  rw [character, map_one, LinearMap.trace_one]

theorem character_le (a : Occupation) (g : H N) :
    ‖character a g‖ ≤ (Module.finrank ℂ (polarization N a) : ℝ) := by
  obtain ⟨z, P, Q, hz, hPQ, hQP, h⟩ := diagonal g
  rw [character_table hPQ hQP h, dimension]
  refine (norm_sum_le _ _).trans_eq ?_
  simp [norm_prod, norm_pow, hz]

theorem character_bound (a : Occupation) (g : H N) : ‖character a g‖ ≤ Energy.envelope N.val a := by
  refine (character_le a g).trans ?_
  have he := (Nat.cast_le (α := ℝ)).mpr (Restriction.dimension N a)
  simpa only [Nat.cast_prod, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    add_comm _ (1 : ℝ), Energy.envelope] using he

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Complete homogeneous polynomial of one occupation in the transverse eigenvalues. -/
def homogeneous (z : I → ℂ) (n : ℕ) : ℂ := ∑ c : Count I n, ∏ i, z i ^ c.qty i

theorem homogeneous_zero (z : I → ℂ) : homogeneous z 0 = 1 := by
  let i : Fin 0 → I := Fin.elim0
  rw [homogeneous, sum_eq_single_of_mem (tally i) (mem_univ _)]
  · rw [← tally_weight, Fintype.prod_empty]
  · intro c _ hc
    obtain ⟨j, rfl⟩ := tally_surjective _ _ c
    exact (hc (congrArg tally (Subsingleton.elim j i))).elim

theorem character_product {z : Axis N → ℂ} {P Q : Matrix (Axis N) (Axis N) ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (h : W g * P = P * Matrix.diagonal z)
    (a : Occupation) : character a g = a.prod (fun _ => homogeneous z) := by
  rw [character_table hPQ hQP h, Finsupp.prod,
    ← prod_coe_sort a.support (fun k => homogeneous z (a k))]
  exact (Fintype.prod_sum (fun k : ↥a.support =>
    fun c : Count (Axis N) (a k.val) => ∏ i, z i ^ c.qty i)).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end
