module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Fix the stretched exponent and the loss per ancestor before
choosing the screening radius. One choice pays both types of group
and every terminal cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open Real (exp)
open NonGaussian Filter

private theorem choose_scales {b γ c χ D : ℝ}
    (hb : 0 < b) (hγ : 0 < γ) (hc : 0 < c) (hχ : 0 < χ) (hD : 0 ≤ D) (C : ℝ) :
    ∀ᶠ R : ℕ in atTop, ∃ H z : ℝ, 0 ≤ H ∧ C + z ≤ c * H^γ ∧
      exp (-(b*R)) + exp (-(b*R)) ≤ exp (-H) ∧
      4*((R:ℝ)^(γ/2)/2) ≤ z ∧ 2*(D + 2*((R:ℝ)^(γ/2)/2)) ≤ z*χ := by
  let m := max 2 (2*(D+1)/χ)
  have ht := (tendsto_rpow_atTop (half_pos hγ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₁ : 0 < c*(b/2)^γ := by positivity
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop C),
    (ht.const_mul_atTop h₁).eventually (eventually_ge_atTop (1+m)),
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hb)).eventually
      (eventually_ge_atTop (Real.log 2))] with R hR hC hm hl
  let t := (R:ℝ)^(γ/2)
  change 1 ≤ t at hR
  change C ≤ t at hC
  change 1+m ≤ c*(b/2)^γ*t at hm
  change Real.log 2 ≤ b/2*R at hl
  have ht' : 0 ≤ t := zero_le_one.trans hR
  have he : (R:ℝ)^γ = t*t := by
    unfold t
    rw [← Real.rpow_add_of_nonneg (Nat.cast_nonneg R) (half_pos hγ).le (half_pos hγ).le,add_halves]
  refine ⟨b/2*R,m*t,by positivity,?_,?_,?_,?_⟩
  · rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg R),he]
    linarith only [hC,mul_le_mul_of_nonneg_right hm ht']
  · rw [← two_mul]
    refine (congrArg (· * exp (-(b*R))) (Real.exp_log (by norm_num : (0:ℝ) < 2)).symm).trans_le ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hl])
  · change 4*(t/2) ≤ m*t
    linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ m from le_max_left _ _) ht']
  have hh : 2*(D+1) ≤ m*χ := (div_le_iff₀ hχ).mp (le_max_right _ _)
  change 2*(D+2*(t/2)) ≤ m*t*χ
  linarith only [mul_le_mul_of_nonneg_right hh ht',mul_le_mul_of_nonneg_left hR hD]

theorem priced_scales {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ r₀ : ℕ, ∃ s ∈ Set.Ioo (0:ℝ) 1, ∀ {b χ D : ℝ}, 0 < b → 0 < χ → 0 ≤ D →
      ∀ᶠ R : ℕ in atTop, ∃ H z : ℝ, Price ν r₀ H z ∧
        exp (-(b*R)) + exp (-(b*R)) ≤ exp (-H) ∧
        4*((R:ℝ)^s/2) ≤ z ∧ 2*(D + 2*((R:ℝ)^s/2)) ≤ z*χ := by
  obtain ⟨r,γ,c,C,hγ,hγ',hc,h⟩ := price hν
  refine ⟨r,γ/2,⟨half_pos hγ,by linarith⟩,?_⟩
  intro b χ D hb hχ hD
  filter_upwards [choose_scales hb hγ hc hχ hD C] with R hR
  obtain ⟨H,z,hH,hz,he⟩ := hR
  exact ⟨H,z,h H z hH hz,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
