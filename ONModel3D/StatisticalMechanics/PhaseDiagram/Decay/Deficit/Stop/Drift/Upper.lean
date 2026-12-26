module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Path

/-! A common positive upper bound for the symmetric drift, obtained with either orientation of
each prefix factorization. See positive/dominance.md (5), positive/insert.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset Schatten

/-- The symmetric part of the prefixes, in the two orientations of a single term. -/
theorem upper_of_timed : ∃ D₀, 0 ≤ D₀ ∧ ∀ {R D : Type} [Fintype R] [DecidableEq R] [Fintype D]
    (t : D → ℕ) (X Y : Matrix D R ℝ), ∃ B : Matrix R R ℝ, B.PosSemidef ∧
      Schatten.norm 4 B ≤ D₀ * min (top X * Schatten.norm 4 Y) (Schatten.norm 4 X * top Y) ∧
      ∀ s, Below ((∑ j ∈ range s, timed t X Y j) + (∑ j ∈ range s, timed t X Y j)ᵀ) B := by
  obtain ⟨D₀,hD,h⟩ := cost_bound_square
  refine ⟨D₀,hD,fun {R D} _ _ _ t X Y => ?_⟩
  have h₁ (U V : Matrix D R ℝ) : Cost (fun s => ∑ j ∈ range s, timed t U V j)
      (top U * Schatten.norm 4 V) := ⟨D,_,fun i => t i + 1,U,V,sum_timed t U V,le_rfl⟩
  rcases le_total (top X * Schatten.norm 4 Y) (Schatten.norm 4 X * top Y) with h₂ | h₂
  · obtain ⟨B,hB,h₃,h₄⟩ := h (h₁ X Y)
    exact ⟨B,hB,by rwa [min_eq_left h₂],fun s => (h₄ s).1⟩
  · obtain ⟨B,hB,h₃,h₄⟩ := h (h₁ Y X)
    refine ⟨B,hB,by rwa [min_eq_right h₂,mul_comm (Schatten.norm 4 X)],fun s => ?_⟩
    simpa only [transpose_sum,timed_transpose,add_comm] using (h₄ s).1

/-- The positive upper bound needed by the stopped diagonal estimate. -/
theorem upper_of_splits : ∃ D₀, 0 ≤ D₀ ∧ ∀ {R : Type} [Fintype R] [DecidableEq R]
    {K τ : ℕ} {G : ℕ → Matrix R R ℝ} {a : ℝ}, Splits K G (· < τ) a →
      (∀ j < τ, (G j)ᵀ = G j) → ∃ B : Matrix R R ℝ, B.PosSemidef ∧
        Schatten.norm 4 B ≤ D₀ * a ∧ ∀ s, Below (∑ j ∈ range (min s τ), G j) B := by
  obtain ⟨D₀,hD,h⟩ := upper_of_timed
  refine ⟨D₀,hD,fun {R} _ _ {K τ G a} ⟨q,T,hT,t,U,V,h₁,h₂,h₃⟩ hg => ?_⟩
  choose B hB h₄ h₅ using fun i => h (t i) (U i) (V i)
  have h₆ := posSemidef_sum univ fun i _ => hB i
  refine ⟨_,h₆,(norm_sum_le (by norm_num) univ B).trans ?_,fun s => ?_⟩
  · exact (sum_le_sum fun i _ => h₄ i).trans (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h₃ hD)
  · let M := ∑ j ∈ range (min s τ), G j
    have hm : Mᵀ = M := by
      unfold M; rw [transpose_sum]
      exact sum_congr rfl fun j hj => hg j (lt_min_iff.mp (mem_range.mp hj)).2
    have h₇ : M = ∑ i, ∑ j ∈ range (min s τ), timed (t i) (U i) (V i) j := by
      rw [sum_comm]
      exact sum_congr rfl fun j hj => h₂ j (lt_min_iff.mp (mem_range.mp hj)).2
    have h₈ : Below (M + M) (∑ i, B i) := by
      conv_lhs => rhs; rw [← hm]
      rw [h₇,transpose_sum,← sum_add_distrib]
      exact Below.sum fun i _ => h₅ i _
    have h₉ := Below.smul (by norm_num : (0 : ℝ) ≤ 1/2) (h₈.add (below_zero h₆))
    rw [add_zero,← two_smul ℝ,← two_smul ℝ,smul_smul,smul_smul] at h₉
    norm_num at h₉
    exact h₉

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
