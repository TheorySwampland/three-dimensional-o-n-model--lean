module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Segmented
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Paid
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Rectangle

/-! Use a full-time drift decomposition on a column. No further time subdivision of the
drift is required for this application. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

variable {Y Ω : Type} [Fintype Ω] {K : ℕ}

def extend [Zero Y] (F : Fin K → Ω → Y) (j : ℕ) (ω : Ω) :=
  if h : j < K then F ⟨j,h⟩ ω else 0

omit [Fintype Ω] in
theorem sum_extend [AddCommMonoid Y] (F : Fin K → Ω → Y) (ω : Ω) (t : ℕ) :
    (∑ j ∈ range (min K t), extend F j ω) =
      ∑ k : Fin K, if k.val < t then F k ω else 0 := by
  have he : range (min K t) = (range K).filter (· < t) := by
    ext j; simp
  rw [he,sum_filter,← Fin.sum_univ_eq_sum_range (fun j => if j < t then extend F j ω else 0)]
  exact sum_congr rfl fun k _ => by simp [extend,k.isLt]

/-- Universal constant in the estimate for a single column of a split drift. -/
structure Ratio (D : ℝ) : Prop where
  pos : 0 < D
  apply : ∀ {Y Ω : Type} [Fintype Y] [DecidableEq Y] [Fintype Ω]
      {K : ℕ} {T : Schatten.Tree Ω} {G : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (G M)}
      {θ c γ : ℝ} {τ : Ω → ℕ} {n : ℕ}
      {F : Fin K → Ω → Matrix Y Unit ℝ} {a : Ω → ℝ},
      Cut.Paid T K fixed θ c γ τ n F a → 0 ≤ θ → θ ≤ 1 → 0 ≤ c → (∀ ω, τ ω ≤ K) →
      ∀ ω, norm 4 (∑ k : Fin K, if k.val < τ ω then F k ω else 0) ≤ D * (c * a ω)

theorem ratio : ∃ D, Ratio D := by
  obtain ⟨D,hD,h⟩ := Row.rough_of_splits
  refine ⟨D,hD,?_⟩
  intro Y Ω _ _ _ K T G fixed θ c γ τ n F a hf hθ hθ' hc hτ ω
  have h₁ := hf.splits hθ hθ' hc hτ (D := extend F) (fun j ω _ => by simp [extend,j.isLt]) ω
  rw [← sum_extend]
  exact (h h₁).norm_le (mul_nonneg hD.le h₁.nonneg) le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
