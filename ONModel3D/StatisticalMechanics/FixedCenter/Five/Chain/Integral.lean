module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Ordinary
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Entropy

/-! Integral comparison of the chord of the two shifted log densities with
the ordinary reference log density at the interpolated position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain

open MeasureTheory Set Split Transport
open Heat (truncated regular_truncated)
open Real (log)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J t : E → ℝ} {D C τ s ℓ h k : ℝ} {d : V → ℝ}
  {π : Measure ((V → ℝ) × (V → ℝ))}
local notation "P" => ((V → ℝ) × (V → ℝ))

theorem SlopeBound.integral_chord (hlip : SlopeBound u v J C) (hn : Network u v J D)
    (hC : 0 ≤ C) (hd : Box d) (hτ : τ ≤ 1) (ht : ∀ e, |t e| ≤ τ)
    (hl : 1 ≤ ℓ) (hl' : ℓ ≤ 2) (hk : 1 ≤ k) (hh : 0 < h) (hs : s ∈ Icc 0 1)
    (hπ : IsPlan (law d (plus u v J t d)) (law d (minus u v J t d)) π)
    (hord : ∀ᵐ z ∂π, z.2 ≤ z.1) :
    (∫ z, (1 - s) * log (density d (plus u v J t d) z.1) +
      s * log (density d (minus u v J t d) z.2) -
      log (density d (base u v J d) (point s z)) ∂π) ≤
        D * τ ^ 2 * Fintype.card V + s * (1 - s) * coefficient D C *
          allowance u v J d ℓ k h π := by
  have hwp := plus_weight u v hn.strength t d
  have hwq := minus_weight u v hn.strength t d
  have hP := hwp.prob hd
  have hQ := hwq.prob hd
  have := hπ.probability
  have hp := hwp.hasDensity hd
  have hq := hwq.hasDensity hd
  have hm := (base_weight u v J d).hasDensity hd
  have hX := hp.ae_mem measurableSet_Icc
  have hY := hq.ae_mem measurableSet_Icc
  have hW := hπ.ae_point_mem hp hq hs
  have hU := ((hπ.integrable_fst hp.integrable_log).const_mul (1 - s)).add
    ((hπ.integrable_snd hq.integrable_log).const_mul s)
  have hV := (integrable_on_box hW (hm.continuousOn.log fun x hx =>
    (hm.pos x hx).ne')).comp_measurable (continuous_point s).measurable
  have hc := hπ.integrable isCompact_Icc hX hY
    (continuous_cost (regular_truncated hh).contDiff.continuous).continuousOn
  have hw := hπ.integrable isCompact_Icc hX hY
    (continuous_ordinaryMoment hn d (zero_le_one.trans hl)).continuousOn
  let A (z : P) := k * cost (truncated h) z + k ^ (1 - ℓ) * ordinaryMoment u v J d ℓ z +
    cost (truncated h) z / h ^ 2
  have hi : Integrable (fun z => k * cost (truncated h) z +
      k ^ (1 - ℓ) * ordinaryMoment u v J d ℓ z) π :=
    (hc.const_mul k).add (hw.const_mul (k ^ (1 - ℓ)))
  have hA : Integrable A π := hi.add (hc.div_const (h ^ 2))
  have he : (∫ z, A z ∂π) = allowance u v J d ℓ k h π := by
    unfold A allowance
    rw [integral_add hi (hc.div_const _), integral_add (hc.const_mul _) (hw.const_mul _),
      integral_const_mul, integral_const_mul, integral_div]
  let B := D * τ ^ 2 * Fintype.card V
  let r := s * (1 - s) * coefficient D C
  have hb : (∫ z, B + r * A z ∂π) = B + r * allowance u v J d ℓ k h π := by
    rw [integral_add (integrable_const _) (hA.const_mul _), integral_const_mul r, he]
    simp
  refine le_trans ?_ hb.le
  refine integral_mono_ae (hU.sub hV) ((integrable_const _).add (hA.const_mul _)) ?_
  filter_upwards [hπ.ae_prod hX hY, hord] with z hz hle
  refine (hlip.log_le hn hC hd hτ ht hz.1 hz.2 hle hs).trans ?_
  have hh' := remainder_charge hn hC hd hl hl' hk hh hz.1 hz.2 hle
  have hscale := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hh' hscale).trans_eq (mul_assoc _ _ _).symm)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain
