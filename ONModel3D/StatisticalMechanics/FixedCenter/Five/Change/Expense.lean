module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Average
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Selection
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Noise.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Sample

/-! Expected error in the actual replica experiment. Marginalization removes
the auxiliary copies from the two terms tested only on the original table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open MeasureTheory Set Replica Linear
open Split (Box base base_weight)

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [Fintype E] [DecidableEq ι]
  {u v : E → ι} {J t : E → ℝ} {D b ℓ σ s q C : ℝ} {d : ι → ℝ}
  {g : (ι → ℝ) → ι → ℝ} {L : Matrix (Option κ) (Option κ) ℝ}

variable {ρ : Measure (ι → ℝ)} [IsProbabilityMeasure ρ]
  {γ : κ → Bool} {B : (ι → ℝ) → Finset ι} {G K P r k W X Z M Y : ℝ}

/-- The pointwise upper bound on the errors in the tangent comparison. -/
def expense (u v : E → ι) (J t : E → ℝ) (D b : ℝ) (d : ι → ℝ) (γ : κ → Bool)
    (σ K P r : ℝ) (L : Matrix (Option κ) (Option κ) ℝ) (s : ℝ)
    (g : (ι → ℝ) → ι → ℝ) (B : (ι → ℝ) → Finset ι) (ω : Sample κ ι) : ℝ :=
  let w := replica ω.1 none
  let z := Coordinate.encode b (fun p => d p.2) ω.1
  Tangent.estimate D b K σ P r (Fintype.card ι) (B w).card
    (Amplify.price u v J (fun e => 2 * t e) d r w) (Tangent.square (displacement L s g z))
    (Tangent.jacobianError g z) (Noise.total γ σ ω)

theorem expense_bound (h : Network u v J D) (hL : Dissipative L q) (hq : 1 ≤ q)
    (hLip : ∃ K, LipschitzWith K g) (hG : ∀ x i, |g x i| ≤ G)
    (hσ : 0 < σ) (hK : 0 ≤ K) (hr : 0 ≤ r) (hP : 0 ≤ P)
    (hbox : ∀ᵐ x ∂ρ, x ∈ Icc 0 d)
    (hB : Measurable B) (hk : (∫ x, ((B x).card : ℝ) ∂ρ) ≤ k)
    (hW : (∫ x, Amplify.price u v J (fun e => 2 * t e) d r x ∂ρ) ≤ W)
    (hX : (∫ ω, Tangent.square (displacement L s g (Coordinate.encode b (fun p => d p.2) ω.1))
      ∂law ρ γ σ) ≤ X)
    (hZ : (∫ ω, Tangent.jacobianError g (Coordinate.encode b (fun p => d p.2) ω.1)
      ∂law ρ γ σ) ≤ Z) :
    let f := expense u v J t D b d γ σ K P r L s g B
    Integrable f (law ρ γ σ) ∧ (∫ ω, f ω ∂law ρ γ σ) ≤
      Tangent.estimate D b K σ P r (Fintype.card ι) k W X Z
        (2 * Real.exp (1 / 2) * Fintype.card (Option κ) * Fintype.card ι) := by
  have := probability_law ρ γ hσ
  have hki := integrable_count (ρ := ρ) hB
  have hwi := Transport.integrable_on_box hbox
    (Amplify.continuous_price h (fun e => 2 * t e) d r).continuousOn
  have hk' := (integral_replica γ hσ none hki.aestronglyMeasurable).trans_le hk
  have hw' := (integral_replica γ hσ none hwi.aestronglyMeasurable).trans_le hW
  exact average_estimate D b σ (Fintype.card ι) hK hP hr
    ⟨integrable_replica γ hσ none hki, hk'⟩ ⟨integrable_replica γ hσ none hwi, hw'⟩
    ⟨Tangent.integrable_square γ hσ b s d hL hq hLip hG, hX⟩
    ⟨Tangent.integrable_jacobianError γ hσ b d hLip, hZ⟩ (Noise.total_bound ρ γ hσ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
