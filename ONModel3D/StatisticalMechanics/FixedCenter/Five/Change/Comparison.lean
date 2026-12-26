module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Support
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Compare

/-! A common full-measure set for all choices of the exceptional sites and
their penalties. The tangent comparison holds there for both experiments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open MeasureTheory Set Replica Linear
open Split (Box base base_weight)

variable {ι κ E : Type} [Fintype ι] [Fintype κ] [Fintype E] [DecidableEq ι] [DecidableEq κ]
  {u v : E → ι} {J t : E → ℝ} {D b ℓ σ s q C : ℝ} {d : ι → ℝ}
  {g : (ι → ℝ) → ι → ℝ} {L : Matrix (Option κ) (Option κ) ℝ}

/-- The tangent lower bound at the original replica, with the Gaussian
readings and scales from the sampling law. -/
def lower (u v : E → ι) (J t : E → ℝ) (D b : ℝ) (d : ι → ℝ) (γ : κ → Bool) (σ : ℝ)
    (L : Matrix (Option κ) (Option κ) ℝ) (s ℓ : ℝ) (g : (ι → ℝ) → ι → ℝ)
    (B : Finset ι) (r : ℝ) (ω : Sample κ ι) : ℝ :=
  let z := Coordinate.encode b (fun p => d p.2) ω.1
  Tangent.lowerBound u v J t D b d (scale γ σ) (reading γ ω.2) none B r ℓ g z
    (displacement L s g z)

theorem ae_lower_le (h : Network u v J D) (hb : 0 < b) (hd : Box d)
    (hL : Dissipative L q) (hg : FieldBound g s C) (hC : 3 + C ≤ q)
    (hs : s ∈ Ioo 0 1) (hℓ : 0 < ℓ) (hr : ℓ ≤ s * (1 - s)) (hLip : ∃ K, LipschitzWith K g)
    (t : E → ℝ) (γ : κ → Bool) (σ : ℝ) (U : (ι → ℝ) → ℝ) :
    ∀ᵐ ω ∂law (Split.law d (base u v J d)) γ σ, ∀ (B : Finset ι) (r : ℝ),
      (∀ x ∈ Icc 0 d, Amplify.A u v J t d B x - r ≤ U x) →
      lower u v J t D b d γ σ L s ℓ g B r ω ≤
        test u v J b d γ σ (experiment L s g 1) U ω +
          ℓ⁻¹ * test u v J b d γ σ (experiment L s g (-ℓ)) (fun _ => 0) ω := by
  have := (base_weight u v J d).prob hd
  have hp := (base_weight u v J d).hasDensity hd
  filter_upwards [ae_differentiable hp hd.pos hb γ σ hLip] with ω hw B r hU
  exact Tangent.transform_raised h hb hd (scale γ σ) (reading γ ω.2) none B
    hL hg hC hs hℓ hr hw hU

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
