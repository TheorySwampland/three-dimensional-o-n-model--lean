module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Sample
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Speed
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Observation
import Mathlib.Tactic

/-! Expected squared displacements and Jacobians under the actual law,
in terms of the endpoint cost and the interpolated Hessian integral. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open MeasureTheory Set Linear Coordinate Transport
open Replica (Sample Stack law)

variable {V κ : Type} [Fintype V] [Fintype κ] [DecidableEq V]
  {g : (V → ℝ) → V → ℝ} {L : Matrix (Option κ) (Option κ) ℝ} {q σ M b s : ℝ}
  {μ ν : Measure (V → ℝ)} [IsProbabilityMeasure μ]
  {π : Measure ((V → ℝ) × (V → ℝ))} {c : ℝ → ℝ}
  {p₁ p₂ : (V → ℝ) → ℝ} {d : V → ℝ}

theorem integral_square_bound (γ : κ → Bool) (hσ : 0 < σ) (b s : ℝ) (d : V → ℝ)
    (hL : Dissipative L q) (hq : 1 ≤ q) (hg : ∃ K, LipschitzWith K g)
    (hM : ∀ x i, |g x i| ≤ M) :
    (∫ ω, square (displacement L s g (encode b (fun p => d p.2) ω.1)) ∂law μ γ σ) ≤
      Fintype.card (Option κ) * ∫ x, ∑ i, g (encode b d x) i ^ 2 ∂μ := by
  let f := fun x => ∑ i, g (encode b d x) i ^ 2
  have hm : Measurable (fun x => g (encode b d x)) :=
    hg.choose_spec.continuous.measurable.comp (measurable_encode _ _)
  have hi : Integrable f μ := by
    refine integrable_finsetSum _ fun i _ => Integrable.of_bound
      (((measurable_pi_apply i).comp hm).pow_const (2 : ℕ)).aestronglyMeasurable
      (M ^ 2) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_sq]
    exact sq_le_sq.mpr ((hM _ _).trans (le_abs_self _))
  have hr (a : Option κ) (_ : a ∈ Finset.univ) := Replica.integrable_replica γ hσ a hi
  have hs := integral_mono (integrable_square γ hσ b s d hL hq hg hM)
    (integrable_finsetSum _ hr) (fun ω => hL.sum_sq_displacement_le hq s g
      (encode b (fun p : Option κ × V => d p.2) ω.1))
  refine hs.trans_eq ?_
  rw [integral_finsetSum _ hr, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun a _ => Replica.integral_replica γ hσ a hi.aestronglyMeasurable

variable [IsProbabilityMeasure ν]

omit [DecidableEq V] in
private theorem speed_cost (hp₁ : HasDensity (Icc 0 d) p₁ μ) (hp₂ : HasDensity (Icc 0 d) p₂ ν)
    (hc : Heat.RegularCost c M) (hπ : IsPlan μ ν π) :
    (∫ z, ∑ i, Transport.speed c z i ^ 2 ∂π) ≤ 2 * ∫ z, cost c z ∂π := by
  have := hπ.probability
  have hi := Heat.first_moment_compact isCompact_Icc (hp₁.ae_mem measurableSet_Icc)
  have hj := Heat.first_moment_compact isCompact_Icc (hp₂.ae_mem measurableSet_Icc)
  exact Heat.integral_speed_sq_le hc ((hπ.integrable_fst hi).prodMk (hπ.integrable_snd hj))

theorem integral_square_le (γ : κ → Bool) (hσ : 0 < σ) (hL : Dissipative L q) (hq : 1 ≤ q)
    (hg : Gradient π c s M g) (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (hp₁ : HasDensity (Icc 0 d) p₁ μ) (hp₂ : HasDensity (Icc 0 d) p₂ ν)
    (hc : Heat.RegularCost c M) (hs : s ∈ Icc 0 1) (hπ : IsPlan μ ν π) :
    (∫ ω, square (displacement L s (Coordinate.field b d g) (encode b (fun p => d p.2) ω.1))
        ∂law (π.map (point s)) γ σ) ≤
      Fintype.card (Option κ) * (2 * ∫ z, cost c z ∂π) := by
  have := hπ.probability
  have hm : IsProbabilityMeasure (π.map (point s)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_point s).measurable.aemeasurable).mpr inferInstance
  refine (integral_square_bound γ hσ b s d hL hq (hg.field_lipschitz hb hd hc.nonneg_bound)
    (hg.field_bounded hb hd)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact (hg.field_sq_le hb hd hp₁ hp₂ hc.toSmooth hs hπ hc.nonneg_bound).trans
    (speed_cost hp₁ hp₂ hc hπ)

theorem integral_jacobianError_le (γ : κ → Bool) (hσ : 0 < σ) (hg : Gradient π c s M g)
    (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (hp₁ : HasDensity (Icc 0 d) p₁ μ) (hp₂ : HasDensity (Icc 0 d) p₂ ν)
    (hc : Heat.RegularCost c M) (hs : s ∈ Icc 0 1) (hπ : IsPlan μ ν π) (hr : Regular (Icc 0 d) c π) :
    (∫ ω, jacobianError (Coordinate.field b d g) (encode b (fun p => d p.2) ω.1)
        ∂law (π.map (point s)) γ σ) ≤
      Fintype.card (Option κ) *
        (2 * energy c π s + 2 * scale b ^ 2 * (2 * ∫ z, cost c z ∂π)) := by
  have := hπ.probability
  have hm : IsProbabilityMeasure (π.map (point s)) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_point s).measurable.aemeasurable).mpr inferInstance
  rw [integral_jacobianError_eq γ hσ b d (hg.field_lipschitz hb hd hc.nonneg_bound)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (hg.field_energy_le hb hd hp₁ hp₂ hc.toSmooth hs hπ hr hc.nonneg_bound).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (speed_cost hp₁ hp₂ hc hπ) (by positivity)) _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent
