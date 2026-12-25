module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Normed.Field.Lemmas

/-! The rank of rows which join two vertices, averaged over the last vertex,
the random order of positive/rankgraph.md (1) without orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank

open Finset Module

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The rows with both ends in `U`, where `T i j` contains the rows of `i` with the partner `j`. -/
def inside (T : V → V → Set (V → Fin 3 → ℝ)) (U : Finset V) : Submodule ℝ (V → Fin 3 → ℝ) :=
  Submodule.span ℝ {w | ∃ i ∈ U, ∃ j ∈ U, w ∈ T i j}

/-- The rank at `i` of the rows of `i` with a partner in `A`. -/
def own (T : V → V → Set (V → Fin 3 → ℝ)) (i : V) (A : Finset V) : ℕ :=
  finrank ℝ (Submodule.span ℝ {x : Fin 3 → ℝ | ∃ j ∈ A, ∃ w ∈ T i j, w i = x})

theorem inside_erase (T : V → V → Set (V → Fin 3 → ℝ))
    (zero : ∀ i j, ∀ w ∈ T i j, ∀ k, k ≠ i → k ≠ j → w k = 0) (U : Finset V) (v : V) (hv : v ∈ U) :
    finrank ℝ (inside T (U.erase v)) + own T v (U.erase v) ≤ finrank ℝ (inside T U) := by
  let p : (V → Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.proj v
  have key := (p.domRestrict (inside T U)).finrank_range_add_finrank_ker
  have h1 : own T v (U.erase v) ≤ finrank ℝ (LinearMap.range (p.domRestrict (inside T U))) := by
    apply Submodule.finrank_mono
    rw [Submodule.span_le]
    rintro x ⟨j, hj, w, hw, rfl⟩
    exact ⟨⟨w, Submodule.subset_span ⟨v, hv, j, mem_of_mem_erase hj, hw⟩⟩, rfl⟩
  have h2 : finrank ℝ (inside T (U.erase v)) ≤
      finrank ℝ (LinearMap.ker (p.domRestrict (inside T U))) := by
    have le : inside T (U.erase v) ≤ inside T U := by
      apply Submodule.span_mono
      rintro w ⟨i, hi, j, hj, hw⟩
      exact ⟨i, mem_of_mem_erase hi, j, mem_of_mem_erase hj, hw⟩
    have ker : inside T (U.erase v) ≤ LinearMap.ker p := by
      rw [inside, Submodule.span_le]
      rintro w ⟨i, hi, j, hj, hw⟩
      exact zero i j w hw v (ne_of_mem_erase hi).symm (ne_of_mem_erase hj).symm
    let f : inside T (U.erase v) →ₗ[ℝ] LinearMap.ker (p.domRestrict (inside T U)) :=
      (Submodule.inclusion le).codRestrict _ fun x => ker x.2
    apply LinearMap.finrank_le_finrank_of_injective (f := f)
    intro x y h
    apply Subtype.ext
    exact congrArg (fun z => ((z : LinearMap.ker (p.domRestrict (inside T U))) : inside T U).1) h
  omega

/-- A lower bound at each vertex, in the form of the recursion over the last vertex. -/
def Lower (T : V → V → Set (V → Fin 3 → ℝ)) (i : V) (ψ : Finset V → ℝ) : Prop :=
  ∀ P : Finset V, i ∉ P → (#P + 1) * ψ P ≤ own T i P + ∑ p ∈ P, ψ (P.erase p)

theorem order_bound (T : V → V → Set (V → Fin 3 → ℝ))
    (zero : ∀ i j, ∀ w ∈ T i j, ∀ k, k ≠ i → k ≠ j → w k = 0)
    (ψ : V → Finset V → ℝ) (lower : ∀ i, Lower T i (ψ i)) (U : Finset V) :
    ∑ i ∈ U, ψ i (U.erase i) ≤ finrank ℝ (inside T U) := by
  induction U using Finset.strongInduction with
  | H U ih =>
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp
  have pos : (0:ℝ) < #U := by exact_mod_cast hU.card_pos
  have h1 : ∀ v ∈ U, ∑ i ∈ U.erase v, ψ i ((U.erase v).erase i) + own T v (U.erase v) ≤
      finrank ℝ (inside T U) := fun v hv => by
    have := ih (U.erase v) (erase_ssubset hv)
    have h := inside_erase T zero U v hv
    have h' : (finrank ℝ (inside T (U.erase v)) : ℝ) + own T v (U.erase v) ≤
      finrank ℝ (inside T U) := by exact_mod_cast h
    linarith
  have h2 := sum_le_sum h1
  rw [sum_const, nsmul_eq_mul, sum_add_distrib] at h2
  have swap : ∑ v ∈ U, ∑ i ∈ U.erase v, ψ i ((U.erase v).erase i) =
      ∑ i ∈ U, ∑ v ∈ U.erase i, ψ i ((U.erase i).erase v) := by
    rw [sum_comm' (t' := U) (s' := fun i => U.erase i)
      (by intro x y; simp only [mem_erase]; tauto)]
    exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by rw [erase_right_comm]
  rw [swap, ← sum_add_distrib] at h2
  have h3 : ∑ i ∈ U, (#U:ℝ) * ψ i (U.erase i) ≤ ∑ i ∈ U,
      (∑ v ∈ U.erase i, ψ i ((U.erase i).erase v) + own T i (U.erase i)) :=
    sum_le_sum fun i hi => by
      have := lower i (U.erase i) (notMem_erase i U)
      have c : ((#(U.erase i) : ℕ) : ℝ) + 1 = #U := by exact_mod_cast card_erase_add_one hi
      rw [c] at this
      linarith
  rw [← mul_sum] at h3
  exact le_of_mul_le_mul_left (h3.trans h2) pos

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank
end
