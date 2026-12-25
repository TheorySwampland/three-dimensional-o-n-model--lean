module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank.Average
public import Mathlib.LinearAlgebra.StdBasis

/-! The mean rank at a vertex with one partner for each coordinate,
positive/rankgraph.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank

open Finset Module

variable {V : Type} [DecidableEq V]

theorem axis_rank {A : Finset V} {S : Set (Fin 3 → ℝ)} (τ : Fin 3 → V)
    (h : ∀ c, τ c ∈ A → Pi.single c 1 ∈ S) :
    #{c | τ c ∈ A} ≤ finrank ℝ (Submodule.span ℝ S) := by
  have ind := (Pi.basisFun ℝ (Fin 3)).linearIndependent.comp
    (fun c : {c // τ c ∈ A} => c.1) Subtype.val_injective
  have := finrank_span_eq_card ind
  rw [Fintype.card_subtype] at this
  refine this.ge.trans (Submodule.finrank_mono (Submodule.span_mono ?_))
  rintro _ ⟨c, rfl⟩
  simpa using h c.1 c.2

/-- Half of the coordinates with a partner before the vertex is a lower bound. -/
theorem lower_axis {T : V → V → Set (V → Fin 3 → ℝ)} {i : V} (τ : Fin 3 → V)
    (h : ∀ c, ∃ w ∈ T i (τ c), w i = Pi.single c 1) :
    Lower T i fun P => (#{c | τ c ∈ P} : ℝ) / 2 := by
  intro P _
  have h1 : (#{c | τ c ∈ P} : ℝ) ≤ own T i P := by
    exact_mod_cast axis_rank τ fun c hc => by
      obtain ⟨w, hw, e⟩ := h c
      exact ⟨τ c, hc, w, hw, e⟩
  have h2 : ∑ p ∈ P, (#{c | τ c ∈ P.erase p} : ℝ) = (#P - 1) * #{c | τ c ∈ P} := by
    have e : ∀ p ∈ P, (#{c | τ c ∈ P.erase p} : ℝ) =
        ∑ c, if τ c ∈ P then (if τ c = p then 0 else 1) else (0:ℝ) := fun p _ => by
      rw [card_filter]
      push_cast
      refine sum_congr rfl fun c _ => ?_
      by_cases h1 : τ c ∈ P <;> by_cases h2 : τ c = p <;> simp [h1, h2]
    rw [sum_congr rfl e, sum_comm, card_filter]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : τ c ∈ P
    · simp only [hc, ite_true, mul_one]
      have : ∀ p ∈ P, (if τ c = p then 0 else 1 : ℝ) = 1 - if τ c = p then 1 else 0 := fun p _ => by
        by_cases h : τ c = p <;> simp [h]
      rw [sum_congr rfl this, sum_sub_distrib, sum_ite_eq]
      simp [hc]
    · simp [hc]
  simp only
  rw [← sum_div, h2]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank
end
