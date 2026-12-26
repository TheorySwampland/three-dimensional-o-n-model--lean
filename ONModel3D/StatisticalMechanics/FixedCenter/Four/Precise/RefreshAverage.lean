module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Chain

/-! Averaging an inequality for a refreshed reading over all sites and tapes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory Scan
variable {T : Type} [Fintype T] [DecidableEq T] {R : ℕ} {P : Plan T R} {c M : ℝ}

theorem weighted_refresh {U : Type} [MeasurableSpace U] (ν : Measure U)
    [IsProbabilityMeasure ν] (hp : Coins P) (hc : 0 ≤ c)
    (f : T → Tape T R → ℝ) (g : T → Tape T R → U → ℝ)
    (hi : ∀ x ω, Integrable (g x ω) ν) (hf : ∀ x ω, f x ω ≤ c * ∫ u, g x ω u ∂ν)
    (hm : ∀ u, (Fintype.card T : ℝ)⁻¹ * ∑ x, ∑ ω, pathMass P.p ω * g x ω u ≤ M) :
    (Fintype.card T : ℝ)⁻¹ * (∑ x, ∑ ω, pathMass P.p ω * f x ω) ≤ c * M := by
  let G (x : T) (u : U) := ∑ ω, pathMass P.p ω * g x ω u
  have hj (x : T) : Integrable (G x) ν :=
    integrable_finsetSum _ fun ω _ => (hi x ω).const_mul _
  have ha : Integrable (fun u => (Fintype.card T : ℝ)⁻¹ * ∑ x, G x u) ν :=
    (integrable_finsetSum _ fun x _ => hj x).const_mul _
  have hle : (∫ u, (Fintype.card T : ℝ)⁻¹ * ∑ x, G x u ∂ν) ≤ M :=
    (integral_mono ha (integrable_const M) hm).trans_eq (by simp)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle hc)
  rw [integral_const_mul, mul_left_comm c, integral_finsetSum _ (fun x _ => hj x)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold G
  rw [integral_finsetSum _ (fun ω _ => (hi x ω).const_mul _), Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [integral_const_mul, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (hf x ω) (hp.path ω)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
