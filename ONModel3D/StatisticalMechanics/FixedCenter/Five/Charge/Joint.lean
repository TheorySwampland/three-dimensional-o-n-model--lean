module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Scale
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Pairing

/-! Sum the endpoint expenditures using the complementary law. The ordinary
gradient estimate follows for every ordered plan with these marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge

open Set MeasureTheory
open Transport (IsPlan)
open Split (avg)

namespace Frame

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Frame V E)
  {k : ℝ}

theorem endpoint_mean (hk : 1 ≤ k) :
    avg G.d G.P (G.endpoint k) ≤
      4 * (G.C * poly G.K) * budget G.u G.v G.J G.t G.d G.ℓ G.r k G.K := by
  unfold avg endpoint
  rw [integral_finsetSum _ fun i _ => G.integrable (G.price_cont _ _),
    ← G.payment_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => G.price_mean hk i

theorem joint_mean (hk : 1 ≤ k) :
    avg G.d G.P (G.endpoint k) + avg G.d G.Q (fun y => G.endpoint k (G.d-y)) ≤
      (8*G.C) * poly G.K * budget G.u G.v G.J G.t G.d G.ℓ G.r k G.K := by
  have h : Continuous (fun y => G.endpoint k (G.d-y)) :=
    (G.endpoint_cont k).comp (continuous_const.sub continuous_id)
  have he : avg G.d G.Q (fun y => G.endpoint k (G.d-y)) = avg G.d G.P (G.endpoint k) := by
    have ht := G.left.avg_flip G.box h
    simp only [sub_sub_cancel] at ht
    exact ht
  rw [he]
  linarith only [G.endpoint_mean hk]

theorem ordinary_point {x y : V → ℝ} (hx : x ∈ Icc 0 G.d) (hy : y ∈ Icc 0 G.d)
    (hxy : y ≤ x) :
    comparison G.u G.v G.J G.d G.ℓ (x,y) ≤ G.endpoint 1 x + G.endpoint 1 (G.d-y) := by
  rw [comparison, endpoint, endpoint, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => G.ordinary_price hx hy hxy i

theorem ordinary_mean {π : Measure ((V → ℝ) × (V → ℝ))} (hπ : IsPlan G.μ G.ν π)
    (ho : ∀ᵐ z ∂π, z.2 ≤ z.1) :
    (∫ z, comparison G.u G.v G.J G.d G.ℓ z ∂π) ≤
      (8*G.C) * poly G.K * budget G.u G.v G.J G.t G.d G.ℓ G.r 1 G.K := by
  have hf : Continuous (G.endpoint 1) := G.endpoint_cont _
  have hg : Continuous (fun y => G.endpoint 1 (G.d-y)) :=
    hf.comp (continuous_const.sub continuous_id)
  have hi := hπ.integrable_fst (G.integrable hf)
  have hj := hπ.integrable_snd (G.right.integrable G.box hg.continuousOn)
  refine le_trans (b := ∫ z, G.endpoint 1 z.1 + G.endpoint 1 (G.d-z.2) ∂π) ?_ ?_
  · refine integral_mono_of_nonneg (.of_forall fun _ => Finset.sum_nonneg fun _ _ =>
      add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
      (hi.add hj) ?_
    filter_upwards [hπ.ae_fst (G.left.ae_mem G.box), hπ.ae_snd (G.right.ae_mem G.box), ho]
      with z hx hy hxy
    exact G.ordinary_point hx hy hxy
  · rw [integral_add hi hj, hπ.integral_fst hf.aestronglyMeasurable,
      hπ.integral_snd hg.aestronglyMeasurable]
    exact G.joint_mean le_rfl

end Frame

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge
end
