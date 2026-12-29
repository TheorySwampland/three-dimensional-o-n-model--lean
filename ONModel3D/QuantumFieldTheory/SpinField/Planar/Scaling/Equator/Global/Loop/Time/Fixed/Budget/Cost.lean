module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Action
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Pi.Bounds

/-! Reserve the angular rate, the actual work and a fixed fraction
of the angular signal in the same time derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Solo (signal q)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p x : ℝ}

private theorem charge {Z W A P X K Q D : ℝ}
    (hz : 0 ≤ Z) (hw : 0 ≤ W) (hq : 0 ≤ Q) (hp : 0 < p)
    (hm : 1/2*Z ≤ P)
    (h : π*(P-X)+π*W+p*Q-K ≤ D - 1/128*A) :
    Z+W+A ≤ 128*(K+π*X)+128*D := by
  linarith only [mul_le_mul_of_nonneg_left hm pi_pos.le,
    mul_nonneg hp.le hq,hz,hw,h,mul_le_mul_of_nonneg_right pi_gt_three.le hz,
    mul_le_mul_of_nonneg_right pi_gt_three.le hw]

private theorem small {C : ℝ} (hC : 0 < C) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1/384 ∧
    ∀ p ∈ Ioc (0:ℝ) p₀, ∀ᶠ x in atBot, C*(p+(exp x)^(1/12:ℝ)) ≤ 1/2 := by
  refine ⟨min (1/384) ((1/4)/C),by positivity,min_le_left ..,?_⟩
  intro p hp
  have hp' := (le_div_iff₀ hC).mp (hp.2.trans (min_le_right ..))
  have ht : Tendsto (fun x => (exp x)^(1/12:ℝ)) atBot (𝓝 0) := by
    simpa only [Function.comp_def,zero_rpow (by norm_num : (1:ℝ)/12 ≠ 0)] using
      ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/12)).tendsto 0).comp
        tendsto_exp_atBot
  filter_upwards [ht.eventually (gt_mem_nhds
    (show (0:ℝ) < (1/4)/C by positivity))] with x hx
  linarith only [hp',(lt_div_iff₀ hC).mp hx]

theorem action_cost (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (hu : α < 1/64) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1/384 ∧ ∀ p ∈ Ioc (0:ℝ) p₀,
    ∀ᶠ x in atBot, ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
      smooth α (action (entropy ν) p x) t ≤ C + 128*smooth α (driver (entropy ν) p x) t := by
  obtain ⟨δ,C,K,hδ,hδ',hC,hK,h⟩ := Solo.bound hν ha hu
  obtain ⟨p₀,hp₀,hp₀',hs⟩ := small hC
  obtain ⟨B,hB,hb⟩ := Solo.strip_bound hν ha
  refine ⟨p₀,hp₀,hp₀',?_⟩
  intro p hp
  have h₀ : p ∈ Ioc (0:ℝ) (1/12) :=
    ⟨hp.1,by linarith only [hp.2,hp₀']⟩
  filter_upwards [hs p hp,tendsto_exp_atBot.eventually (gt_mem_nhds hδ)] with x hx h₁
  have h₂ := h₁.trans hδ'
  have h₃ : exp x ∈ Ioc (0:ℝ) 1 := ⟨exp_pos _,by linarith only [h₂]⟩
  refine ⟨128*(K+π*B),by positivity,fun t => ?_⟩
  rw [action_eq hν ha hp.1 h₂.le]
  have hz := smooth_nonneg ha (retained_nonneg hν p) t
  have hw := smooth_nonneg ha (Solo.work_positive hν hp.1 h₂.le) t
  have hm := Solo.mask_lower hν ha hC.le hp.1 h₃ hx t
  have hh := charge hz hw (Solo.cap_nonneg hν ha p x t) hp.1 hm (h p h₀ x t h₁.le)
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_of_le_one_right hK.le (rpow_le_one h₃.1.le h₃.2 (by norm_num)))
      (mul_le_mul_of_nonneg_left (hb t) pi_pos.le)) (by norm_num)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
