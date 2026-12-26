module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Pair
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Compact
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Boundary
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Bregman
import Mathlib.Tactic.Linarith

/-! The weighted differential estimate in heat.md (7). The score budget
is the same one used to bound the decrease of cost along the heat flow. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential

open MeasureTheory Set Transport Heat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
  {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {π : Measure ((ι → ℝ) × (ι → ℝ))} {p q a b : (ι → ℝ) → ℝ}
  {Sp Sq : (ι → ℝ) → (ι → ℝ)} {c : ℝ → ℝ} {L Λ J : ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

/-- Control of the total differential cost, including integrability. -/
theorem budget (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (hSp : LogSlope d p Sp) (hSq : LogSlope d q Sq)
    (hc : RegularCost c L) (hΛ : 0 ≤ Λ) (ha : ContinuousOn a (Icc 0 d))
    (hb : ContinuousOn b (Icc 0 d))
    (hub : ∀ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d, y ≤ x → ∀ v ∈ Icc (0 : E) (fun _ => L),
      (∑ i, v i * (Sp x i - Sq y i)) ≤ Λ * (∑ i, (v i)^2) + a x + b y)
    (hJ : (∫ x, a x ∂μ) + (∫ y, b y ∂ν) ≤ J)
    (hπ : IsPlan μ ν π) (hord : ∀ᵐ z ∂π, z.2 ≤ z.1) (hr : Regular (Icc 0 d) c π) :
    Integrable (debit c π) π ∧
      (∫ z, debit c π z ∂π) ≤ 2 * Λ * (∫ z, cost c z ∂π) + J := by
  have h1 := integral_charge hd hp hq hSp hSq hc hπ hr
  have h2 := integrable_pairing hp hq hSp hSq hc.toSmooth hπ
  have hi : Integrable (debit c π) π := integrable_finsetSum _ fun i _ => (h1 i).1
  have h3 : (∫ z, debit c π z ∂π) ≤
      ∫ z, ∑ i, speed c z i * (Sp z.1 i - Sq z.2 i) ∂π := by
    unfold debit
    rw [integral_finsetSum _ (fun i _ => (h1 i).1), integral_finsetSum _ (fun i _ => h2 i)]
    exact Finset.sum_le_sum fun i _ => (h1 i).2
  have hμ := hp.ae_mem measurableSet_Icc
  have hν := hq.ae_mem measurableSet_Icc
  have hC := hπ.integrable isCompact_Icc hμ hν (continuous_cost hc.contDiff.continuous).continuousOn
  have hA := integrable_on_box hp ha
  have hB := integrable_on_box hq hb
  have hx := hπ.integrable_fst hA
  have hy := hπ.integrable_snd hB
  have h4 : (∫ z, ∑ i, speed c z i * (Sp z.1 i - Sq z.2 i) ∂π) ≤
      ∫ z, 2 * Λ * cost c z + a z.1 + b z.2 ∂π := by
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => h2 i)
      (((hC.const_mul (2 * Λ)).add hx).add hy) ?_
    filter_upwards [hπ.ae_prod hμ hν, hord] with z hz hz'
    refine (hub _ hz.1 _ hz.2 hz' _ (hc.speed_mem hz')).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (hc.speed_sq_le z) hΛ]
  erw [integral_add ((hC.const_mul (2 * Λ)).add hx) hy, integral_add (hC.const_mul _) hx,
    integral_const_mul, hπ.integral_fst hA.aestronglyMeasurable,
    hπ.integral_snd hB.aestronglyMeasurable, add_assoc] at h4
  exact ⟨hi, (h3.trans h4).trans (add_le_add_right hJ _)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential
end
