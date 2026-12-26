module

public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Decomposition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Dimension of an algebraic sum with finitely many nontrivial terms.
The ambient space of waves need not be finite-dimensional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

open Module Finset

variable {ι M : Type*} [AddCommGroup M] [Module ℂ M] {P : ι → Submodule ℂ M}

theorem finrank_sup (hi : iSupIndep P) (hf : ∀ i, Module.Finite ℂ (P i)) (s : Finset ι) :
    finrank ℂ ↥(s.sup P) = ∑ i ∈ s, finrank ℂ (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hd : Disjoint (P i) (s.sup P) := by
      rw [Finset.sup_eq_iSup]
      exact hi.disjoint_biSup (y := (s : Set ι)) his
    have ht := Submodule.finite_finset_sup s P
    have he := Submodule.finrank_sup_add_finrank_inf_eq (P i) (s.sup P)
    rw [hd.eq_bot,finrank_bot,add_zero,ih] at he
    rw [sup_insert,sum_insert his,he]

theorem finite_sum (hi : iSupIndep P) (hf : ∀ i, Module.Finite ℂ (P i))
    (hs : {i | P i ≠ ⊥}.Finite) :
    Module.Finite ℂ (↥(⨆ i, P i)) ∧
    HasSum (fun i => finrank ℂ (P i)) (finrank ℂ (↥(⨆ i, P i))) := by
  have hz (i : ι) (h : i ∉ hs.toFinset) : P i = ⊥ :=
    by_contra fun hi => h (hs.mem_toFinset.mpr hi)
  have he : (⨆ i, P i) = hs.toFinset.sup P := by
    refine le_antisymm (iSup_le fun i => ?_) (Finset.sup_le fun i _ => le_iSup P i)
    by_cases h : i ∈ hs.toFinset
    · exact Finset.le_sup h
    rw [hz i h]
    exact bot_le
  rw [he]
  refine ⟨Submodule.finite_finset_sup _ _,?_⟩
  rw [finrank_sup hi hf hs.toFinset]
  exact hasSum_sum_of_ne_finset_zero fun i h => by rw [hz i h,finrank_bot]

theorem finrank_iSup [Fintype ι] (hi : iSupIndep P) (hf : ∀ i, Module.Finite ℂ (P i)) :
    finrank ℂ (↥(⨆ i, P i)) = ∑ i, finrank ℂ (P i) := by
  have he : (⨆ i, P i) = univ.sup P := by rw [Finset.sup_eq_iSup]; simp
  rw [he,finrank_sup hi hf]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
