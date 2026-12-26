module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Scale.Range

/-! Compare the two cutoff powers on the early layers and absorb every later cutoff by one power of the lattice ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory Cumulant
open Cumulant.Model (Param IsFace)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Merge (Levels)

variable {ι : Type} [DecidableEq ι] {x y : ι → Site} {A : Finset ι} {P : Param}
  {J t l : ℕ} {W X : ℝ} {s s' : State ι} {D : Finset (Finset (Option ι))}

namespace Range
variable (h : Range P W X J)
include h

theorem top_bound : top X ≤ (P.M:ℝ) ^ (10^8:ℝ) := by
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by have := h.ratio; positivity)
    h.lower (by positivity : 0 ≤ (10^8:ℝ)))
  rw [← Real.rpow_mul (zero_le_one.trans h.ratio.le)]
  norm_num [slack,top]

theorem ratio_eq (hl : l ≤ P.J) : P.ratio l = W / (P.M:ℝ)^l * top X := by
  have hm := h.positive
  rw [Param.ratio,max_eq_right ((one_le_div (by positivity)).mpr (h.large.low_at hl)),
    h.scale,mul_comm W,mul_div_assoc,mul_comm]

theorem small_cut (hl : l ∈ Icc 1 J) :
    P.ratio l ^ P.ε ≤ (W/(P.M:ℝ)^l)^(1/10^6:ℝ) := by
  have hm := h.positive
  have hw := h.width
  have h₁ : (P.M:ℝ) ≤ W/(P.M:ℝ)^l :=
    (le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_right (le_self_pow₀ h.large.base.le (by decide : 60 ≠ 0))
        (by positivity)).trans (h.small.room l hl))
  have h₂ : P.ratio l ≤ (W/(P.M:ℝ)^l)^(1+10^8:ℝ) := by
    rw [h.ratio_eq ((mem_Icc.mp hl).2.trans h.stages),Real.rpow_add (by positivity),Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (h.top_bound.trans (Real.rpow_le_rpow hm.le h₁
      (by positivity))) (by positivity)
  rw [h.exponent]
  refine (Real.rpow_le_rpow (zero_le_one.trans (P.one_ratio l)) h₂ slack'_pos.le).trans ?_
  rw [← Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (h.large.base.le.trans h₁) (by norm_num [slack'])

theorem first_power (hl : l ∈ Icc 1 J) : P.ratio l ^ P.ε ≤
    (first P J W).ratio l ^ (first P J W).ε := by
  have hm := h.positive
  have hw := h.width
  exact (h.small_cut hl).trans (Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by norm_num))

theorem late_cut (hl : J < l) (hl' : l ≤ P.J) : P.ratio l ^ P.ε ≤ P.M := by
  have hm := h.positive
  have h₀ : W / (P.M:ℝ)^l ≤ (P.M:ℝ)^61 := (div_le_iff₀ (by positivity)).mpr
    (h.small.high.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.large.base.le hl.le)
      (by positivity)))
  have h₁ : P.ratio l ≤ (P.M:ℝ)^(((61:ℕ):ℝ)+10^8) := by
    rw [h.ratio_eq hl',Real.rpow_add hm,Real.rpow_natCast]
    exact mul_le_mul h₀ h.top_bound (zero_le_one.trans (top_ge h.ratio.le)) (by positivity)
  rw [h.exponent]
  refine (Real.rpow_le_rpow (zero_le_one.trans (P.one_ratio l)) h₁ slack'_pos.le).trans ?_
  rw [← Real.rpow_mul hm.le]
  exact (Real.rpow_le_rpow_of_exponent_le h.large.base.le
    (by norm_num [slack'] : (((61:ℕ):ℝ)+10^8)*slack' ≤ 1)).trans_eq (Real.rpow_one _)

theorem gain_le (hp : P.Fits) (hl : l ∈ Icc 1 J) : (first P J W).gain l ≤ P.gain l := by
  have hm := h.positive
  have h₁ := hp.power l
  have h₂ := h.first_power hl
  have h₃ := h₁.trans h₂
  have := hp.one
  have : 0 < Source.gain := by norm_num [Source.gain]
  unfold Param.gain
  change (1+P.Λ) * (4*Source.gain / (P.M^10 * (first P J W).ratio l^(first P J W).ε))^P.K ≤ _
  gcongr

end Range

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
