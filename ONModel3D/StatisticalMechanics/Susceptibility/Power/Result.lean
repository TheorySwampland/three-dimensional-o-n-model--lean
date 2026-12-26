module

public import ONModel3D.StatisticalMechanics.Susceptibility.Power.Balance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The strict lower power for the XY field stiffness at the susceptibility
threshold, in the radial normalization of window (2). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Power

open Filter
open QuantumFieldTheory.SpinField.NonGaussian (betaChi)
open scoped Topology

theorem strict {C : ℝ} (hC : 0 < C) (h : Moment.Steps C) (hl : Moment.Lower) :
    ∃ γ c h₀ : ℝ, 0 < γ ∧ γ < 1/2 ∧ 0 < c ∧ 0 < h₀ ∧
      ∀ h ∈ Set.Ioc (0 : ℝ) h₀, c * h ^ γ ≤ Moment.planar betaChi h := by
  obtain ⟨B,K,hB,hB',hK,hu⟩ := upper
  obtain ⟨d,A,γ,hd,hA,hA',hgap,hγ,hγ',he⟩ := exponent hB hB'
  obtain ⟨c,hc,hlo⟩ := hl A hA hA'
  let D := start C * Real.exp (2*C) * (K * (2:ℝ)^B + 2)
  have ht := tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hγ)
  have hs : ∀ᶠ u : ℝ in 𝓝[>] 0, 1 ≤ u ^ (-γ) ∧ D * (u ^ (-γ))^(d*B) < c * (u ^ (-γ))^A :=
    ht.eventually ((eventually_ge_atTop (1 : ℝ)).and (eventually_lt hc D hgap))
  obtain ⟨u₀,hu₀,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hs
  refine ⟨γ, 1, u₀, hγ, hγ', zero_lt_one, hu₀, ?_⟩
  intro u hmem
  obtain ⟨hR,hlt⟩ := hsub hmem
  rw [one_mul]
  by_contra! hsmall
  have hr := mul_le_mul_of_nonneg_left hsmall.le (Real.rpow_nonneg hmem.1.le (-γ))
  rw [← Real.rpow_add hmem.1, neg_add_cancel, Real.rpow_zero] at hr
  exact hlt.not_ge (constrain hC h (zero_lt_one.trans hA) hc hlo
    (by linarith only [hB]) hK hu hd he hmem.1 hR hr)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Power
