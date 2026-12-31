module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Triangular
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.Linarith

/-! Order the spectral coordinates by decreasing radial
multiplier. The rank counts strictly larger multipliers, so
multiplicities stay in the same filtration step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift

open Filter
open scoped Topology

open Finset
open scoped Classical
variable {U ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype ι]
    (e : Module.Basis ι ℝ U) (d : ι → ℝ)

def rank (i : ι) : ℕ := #{j : ι | d i < d j}

theorem rank_lt {i j : ι} (h : d j < d i) : rank d i < rank d j := by
  apply card_lt_card
  refine ⟨fun a ha => mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp ha).2⟩,?_⟩
  intro hs
  exact lt_irrefl (d i) (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ i,h⟩))).2

theorem last_lt (i : ι) : rank d i < Fintype.card ι := by
  rw [← card_univ]
  apply card_lt_card
  exact ⟨filter_subset _ _,fun hs => lt_irrefl (d i) (mem_filter.mp (hs (mem_univ i))).2⟩

def flag (n : ℕ) : Submodule ℝ U where
  carrier := {x | ∀ i, rank d i < n → e.repr x i = 0}
  zero_mem' _ _ := by simp
  add_mem' hx hy i hi := by rw [map_add,Finsupp.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' a x hx i hi := by rw [map_smul,Finsupp.smul_apply,hx i hi,smul_zero]

theorem flag_zero : flag e d 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ _ h => (Nat.not_lt_zero _ h).elim

theorem flag_end : flag e d (Fintype.card ι) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => (Submodule.mem_bot ℝ).mpr ?_
  apply e.repr.injective
  ext i
  rw [map_zero,Finsupp.zero_apply]
  exact hx i (last_lt d i)

theorem triangular (R : U →L[ℝ] U)
    (h : ∀ i j, d j ≤ d i → e.repr (e j - R (e j)) i = 0)
    {n : ℕ} {x : U} (hx : x ∈ flag e d n) : x-R x ∈ flag e d (n+1) := by
  let N : U →L[ℝ] U := 1 - R
  change N x ∈ flag e d (n+1)
  rw [← e.sum_repr x,map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  by_cases hj : rank d j < n
  · rw [hx j hj,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  intro i hi
  apply h i j
  by_contra! he
  exact hj (lt_of_lt_of_le (rank_lt d he) (Nat.le_of_lt_succ hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift
end
