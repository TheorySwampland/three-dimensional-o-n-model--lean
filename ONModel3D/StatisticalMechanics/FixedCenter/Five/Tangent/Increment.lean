module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Size
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Prediction
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Clip
import Mathlib.Tactic

/-! A mixer annihilating common velocities is charged only for deviations
from the original replica. Their mean squares are prediction losses. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open MeasureTheory Set Linear Coordinate Transport
open scoped Matrix
open Replica (Sample Stack law)

variable {V κ R : Type} [Fintype V] [Fintype κ] [Fintype R] [DecidableEq V]
  {g : (V → ℝ) → V → ℝ} {q σ M b s : ℝ}
  {μ ν : Measure (V → ℝ)} [IsProbabilityMeasure μ]
  {π : Measure ((V → ℝ) × (V → ℝ))} {c : ℝ → ℝ}
  {p₁ p₂ : (V → ℝ) → ℝ} {d : V → ℝ}

theorem integral_square_predict_le {L : Matrix (Option κ) (Option κ) ℝ}
    (γ : κ → Bool) (hσ : 0 < σ) (b s : ℝ) (d : V → ℝ) (hL : Dissipative L q) (hq : 1 ≤ q)
    (hz : ∀ r : ℝ, L *ᵥ (fun _ => r) = 0) (hg : ∃ K, LipschitzWith K g)
    (hM : ∀ x i, |g x i| ≤ M) :
    (∫ ω, square (displacement L s g (encode b (fun p => d p.2) ω.1)) ∂law μ γ σ) ≤
      ∑ j : κ, 2 * Heat.predictionLoss μ id (g ∘ encode b d) (Replica.scale γ σ (some j)) := by
  let v := g ∘ encode b d
  have hm : Measurable v := hg.choose_spec.continuous.measurable.comp (measurable_encode _ _)
  have hv (x i) : |v x i| ≤ M := hM _ _
  let δ (a : Option κ) (ω : Sample κ V) :=
    ∑ i, (v (replica ω.1 a) i - v (replica ω.1 none) i) ^ 2
  have hi (a : Option κ) (_ : a ∈ Finset.univ) : Integrable (δ a) (law μ γ σ) :=
    integrable_finsetSum _ fun i _ => Replica.integrable_replica_sub_sq μ γ hσ a hm hv i
  refine (integral_mono (integrable_square γ hσ b s d hL hq hg hM) (integrable_finsetSum _ hi)
    (fun ω => hL.sum_sq_displacement_sub_le hq hz s g
      (encode b (fun p : Option κ × V => d p.2) ω.1) none)).trans_eq ?_
  rw [integral_finsetSum _ hi, Fintype.sum_option]
  have he : δ none = fun _ => 0 := by funext ω; simp [δ]
  rw [he, integral_zero, zero_add]
  exact Finset.sum_congr rfl fun j _ => Replica.integral_squareError μ γ hσ j hm hv

theorem integral_square_increment_le {L : Matrix (Option (R ⊕ R)) (Option (R ⊕ R)) ℝ}
    (hσ : 0 < σ) (hL : Dissipative L q) (hq : 1 ≤ q)
    (hz : ∀ r : ℝ, L *ᵥ (fun _ => r) = 0)
    (hg : Gradient π c s M g) (hb : 0 < b) (hd : ∀ i, 0 < d i) (hM : 0 ≤ M)
    (hp₁ : HasDensity (Icc 0 d) p₁ μ) (hp₂ : HasDensity (Icc 0 d) p₂ ν)
    (hs : s ∈ Icc 0 1) (hπ : IsPlan μ ν π) :
    (∫ ω, square (displacement L s (Coordinate.field b d g) (encode b (fun p => d p.2) ω.1))
        ∂law (π.map (point s)) (Replica.increment R) σ) ≤
      Fintype.card R * 2 * (Heat.weightedLoss π (clip b ∘ d) c σ s +
        Heat.weightedLoss π (clip b ∘ d) c (2 * σ) s) := by
  have := hπ.probability
  have hm : IsProbabilityMeasure (π.map (point s)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_point s).measurable.aemeasurable).mpr inferInstance
  refine (integral_square_predict_le (Replica.increment R) hσ b s d hL hq hz
    (hg.field_lipschitz hb hd hM) (hg.field_bounded hb hd)).trans_eq ?_
  rw [Fintype.sum_sum_type]
  simp only [Replica.scale_inl, Replica.scale_inr, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Heat.predictionLoss_field hg hb hd hM hp₁ hp₂ hs hπ hσ,
    Heat.predictionLoss_field hg hb hd hM hp₁ hp₂ hs hπ (mul_pos zero_lt_two hσ)]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent
