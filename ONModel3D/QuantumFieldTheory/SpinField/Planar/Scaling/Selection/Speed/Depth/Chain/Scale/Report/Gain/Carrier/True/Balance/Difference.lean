module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Compare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A moment bound for replacing one exchange by its finite word value.
The rate is independent of the letter alphabet and the width of the cells. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Tier (mix duo coarse earlier refill)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open UniqueCFT.Report (Law)
open Real (log exp)
open scoped Classical ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

theorem difference_moment {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ k : ℕ, 0 < k →
    ∃ C > (0:ℝ), ∃ c > (0:ℝ),
    ∀ {F E : Type} [Fintype F] [Fintype E] [Nonempty F] [Nonempty E]
      [MeasurableSpace F] [MeasurableSingletonClass F] [MeasurableSpace E] [MeasurableSingletonClass E]
      {L n : ℕ} {P : Sensor F 0 L} {K : F → Law E},
      Floor P κ → Floor (coarse P K) κ → 16 ≤ n →
      (mix P (coarse P K) (earlier 0)).Small n (domain n) δ →
      (∫ σ, ∑ x : Word (F × E) n, (duo P K).weight x σ *
        |difference ν P (coarse P K) x σ|^k ∂ν.toMeasure) ≤ (C*exp (-(c*n)))^k := by
  obtain ⟨δ,C₀,c,hδ,hC₀,hc,h⟩ := simultaneous hν
  obtain ⟨A,hA,hdec⟩ := power_decay 2 hc
  refine ⟨δ,hδ,fun κ hκ hκ' k hk => ?_⟩
  let H := (4*|log κ|)^(k-1) * (κ^2)⁻¹
  have hH : 0 ≤ H := by positivity
  let C := max 1 (H*C₀*A)
  have hC : 1 ≤ C := le_max_left _ _
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨C,one_pos.trans_le hC,c/2/k,by positivity,?_⟩
  intro F E _ _ _ _ _ _ _ _ L n P K hP hQ hn hs
  let M := mix P (coarse P K) (earlier 0)
  have hrec := Tier.records_draw M ν n
  obtain ⟨Z,⟨B,hZ⟩,_,hZm,hZb⟩ := h hn hs
  have hZs (y : Word (F × E) n) : Integrable (fun σ => M.weight y σ*Z (y,σ)) ν.toMeasure :=
    Integrable.of_bound ((M.weight_test y).1.mul (hZ.1.comp measurable_prodMk_left)).aestronglyMeasurable
      B (.of_forall fun σ => by
        rw [Real.norm_eq_abs,abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) ((M.weight_test y).2 σ)).trans (hZ.2 _))
  have hav : (∫ q, Z q ∂words ((reader M).draw ν) n ⊗ₘ M.posterior ν n) =
      ∫ σ, ∑ y, M.weight y σ*Z (y,σ) ∂ν.toMeasure := by
    rw [hrec.average hZ]
    exact integral_congr_ae (.of_forall fun σ => M.integral_draw σ fun y => Z (y,σ))
  have hle (σ : Ω) : ∑ x : Word (F × E) n, (duo P K).weight x σ *
      |difference ν P (coarse P K) x σ|^k ≤ H * ∑ y, M.weight y σ*Z (y,σ) := by
    rw [← Tier.refill_mean,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ ((duo P K).weight_pos x σ).le
    unfold H
    rw [mul_assoc,show |difference ν P (coarse P K) x σ|^k =
      |difference ν P (coarse P K) x σ|^(k-1) * |difference ν P (coarse P K) x σ| from
        by rw [← pow_succ,Nat.sub_add_cancel hk]]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (difference_bound hκ hκ' hP hQ ν x σ) _)
      (difference_le hκ hP hQ hZb x σ) (abs_nonneg _) (by positivity)
  calc
    _ ≤ ∫ σ, H * ∑ y, M.weight y σ*Z (y,σ) ∂ν.toMeasure :=
      integral_mono_of_nonneg (.of_forall fun σ => sum_nonneg fun x _ =>
        mul_nonneg ((duo P K).weight_pos x σ).le (by positivity))
          ((integrable_finsetSum _ fun y _ => hZs y).const_mul H) (.of_forall hle)
    _ = H * ∫ q, Z q ∂words ((reader M).draw ν) n ⊗ₘ M.posterior ν n := by
      rw [integral_const_mul,hav]
    _ ≤ H * (C₀*(1+(n:ℝ))^2*exp (-(c*n))) := mul_le_mul_of_nonneg_left hZm hH
    _ ≤ H * (C₀*(A*exp (-(c/2*n)))) := by
      rw [mul_assoc C₀]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdec n (Nat.cast_nonneg _)) hC₀.le) hH
    _ = H*C₀*A * exp (-(c/2/k*n))^k := by
      rw [← Real.exp_natCast_mul,show (k:ℝ) * -(c/2/k*n) = -(c/2*n) from by field_simp]
      ring
    _ ≤ C^k * exp (-(c/2/k*n))^k :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_self_pow₀ hC hk.ne')) (by positivity)
    _ = _ := (mul_pow ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
