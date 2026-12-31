module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius.Moment
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Drag

/-! Every distinct vertex of a route costs one inverse square root.
The squared-radius product therefore has a lower-tail exponent of one quarter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius

open Filter MeasureTheory
open scoped ENNReal

variable {N : ℕ+} {I : Type} {β : ℝ}

theorem price_eq (σ : I → Spin N) (S : Finset I) :
    (∏ i ∈ S, price (σ i)) = Sign.weight |Sign.axis σ| S ^ (-(1:ℝ)/4) := by
  rw [Sign.weight,← Real.finsetProd_rpow _ _ (fun _ _ => sq_nonneg _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  change |(σ i).val 0| ^ (-(1:ℝ)/2) = (|(σ i).val 0|^2)^(-(1:ℝ)/4)
  rw [← Real.rpow_natCast_mul (abs_nonneg _)]
  norm_num

theorem tail (hN : 2 ≤ N.val) (_hβ : 0 < β) :
    ∃ C > (0:ℝ), ∀ {I : Type} [AddCommGroup I] [Fintype I] [DecidableEq I]
      (p : Site →+ I) (h : ℝ), 0 < h → h ≤ 1 → ∀ (S : Finset I) (t : ℝ),
        (Ghost.law N β p h).real {σ | Sign.weight |Sign.axis σ| S < Real.exp (-t)} ≤
          Real.exp (C * S.card - t/4) := by
  obtain ⟨B,hB,hb⟩ := moment hN β
  have hp := zero_lt_one.trans_le hB
  refine ⟨Real.log B + 1,add_pos_of_nonneg_of_pos (Real.log_nonneg hB) one_pos,?_⟩
  intro I _ _ _ p h hh hu S t
  let μ := Ghost.law N β p h
  let F (σ : I → Spin N) := ∏ i ∈ S, price (σ i)
  have h₀ : 0 ≤ᵐ[μ] F := ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => price_nonneg _
  obtain ⟨hi,hm⟩ := hb p h hh hu S
  have hs : {σ | Sign.weight |Sign.axis σ| S < Real.exp (-t)} ≤ᵐ[μ]
      {σ | Real.exp (t/4) ≤ F σ} := by
    filter_upwards [nonzero N β p h] with σ hσ hlt
    have hx : 0 < Sign.weight |Sign.axis σ| S :=
      Finset.prod_pos fun i _ => sq_pos_of_pos (abs_pos.mpr (hσ i))
    change Real.exp (t/4) ≤ ∏ i ∈ S, price (σ i)
    rw [price_eq]
    have he : Real.exp (t/4) = Real.exp (-t) ^ (-(1:ℝ)/4) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    rw [he]
    exact Real.rpow_le_rpow_of_nonpos hx (show Sign.weight |Sign.axis σ| S < _ from hlt).le
      (by norm_num)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)) ?_
  change μ.real {σ | Real.exp (t/4) ≤ F σ} ≤ _
  apply le_of_mul_le_mul_left _ (Real.exp_pos (t/4))
  refine (mul_meas_ge_le_integral_of_nonneg h₀ hi _).trans (hm.trans ?_)
  rw [← Real.exp_add,← Real.exp_log hp,← Real.exp_natCast_mul,Real.exp_le_exp,Real.log_exp]
  linarith only [Nat.cast_nonneg (α := ℝ) S.card]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius
end
