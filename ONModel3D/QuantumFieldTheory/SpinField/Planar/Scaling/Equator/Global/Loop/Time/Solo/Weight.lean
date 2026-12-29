module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Weight.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mean of the far contribution under the aperture law -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Weight

open MeasureTheory Real Set Filter
open Potential.Power (law probability support)
open UniqueCFT.Selection.FiniteArm

variable {p ε θ u : ℝ}

private theorem exact_far (hp : 0 < p) (hu : 0 < u) (ht : 0 < θ) :
    (∫ z, far (u*z) θ ∂law p) =
      p*(u/θ) * ((min 1 (64*θ/u))^(p+1)/(p+1)) := by
  let a := min 1 (64*θ/u)
  have ha : 0 < a := by unfold a; positivity
  have hi : Ioc (0:ℝ) 1 ∩ Iic (64*θ/u) = Ioc 0 a := by
    ext z
    simp only [a,mem_inter_iff,mem_Ioc,mem_Iic,le_min_iff]
    grind
  rw [Potential.Power.integral hp,slopeMoment,← integral_power (by linarith : -1 < p) ha.le,
    ← integral_const_mul,← hi,← setIntegral_indicator measurableSet_Iic]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z hz
  have he : u*z/64 ≤ θ ↔ z ≤ 64*θ/u := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<64),le_div_iff₀ hu,mul_comm u z,mul_comm θ]
  simp only [far,he,Set.indicator,mem_Iic]
  split
  · have hm := rpow_add hz.1 (p-1) 1
    rw [sub_add_cancel,rpow_one] at hm
    rw [hm]
    ring
  rw [mul_zero]

private theorem average_far (hp : 0 < p) (hp' : p ≤ 1/2) (he : 0 < ε) (ht : 0 < θ)
    (hu : u ≤ ε) (hl : ε/2 ≤ u) :
    (∫ z, far (u*z) θ ∂law p) ≤ 10000*p*cap p ε θ := by
  have hu' := (half_pos he).trans_le hl
  let a := min (1:ℝ) (64*θ/u)
  have ha : 0 < a := by unfold a; positivity
  have h₁ : a ≤ 1 := min_le_left ..
  have h₂ : a ≤ 64*θ/u := min_le_right ..
  have ha' : a ≤ 128*(θ/ε) := by
    refine h₂.trans ?_
    rw [← mul_div_assoc,div_le_div_iff₀ hu' he]
    linarith only [mul_le_mul_of_nonneg_left hl ht.le]
  have hq : a^p ≤ 128*q p ε θ := by
    rw [q,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 128)]
    refine le_min ?_ ?_
    · refine (rpow_le_rpow ha.le ha' hp.le).trans ?_
      rw [mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by linarith))
        (by positivity)
    have hh := rpow_le_one ha.le h₁ hp.le
    linarith
  rw [exact_far hp hu' ht]
  change p*(u/θ)*(a^(p+1)/(p+1)) ≤ _
  rw [rpow_add_one ha.ne']
  refine (mul_le_mul_of_nonneg_left (div_le_self (by positivity)
    (le_add_of_nonneg_left hp.le)) (by positivity)).trans ?_
  rw [cap,mul_min_of_nonneg _ _ (by positivity : 0 ≤ 10000*p)]
  have hf : u/θ*a ≤ 64 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ht,mul_comm]
    exact (le_div_iff₀ hu').mp h₂
  apply le_min
  · calc
      _ = p*(u/θ*a)*a^p := by ring
      _ ≤ p*64*(128*q p ε θ) := mul_le_mul (mul_le_mul_of_nonneg_left hf hp.le) hq
        (by positivity) (by positivity)
      _ ≤ _ := by
        have hq₀ : 0 ≤ q p ε θ := by unfold q; positivity
        linarith only [mul_nonneg hp.le hq₀]
  have hpow := (mul_le_of_le_one_left ha.le (rpow_le_one ha.le h₁ hp.le)).trans h₁
  refine (mul_le_of_le_one_right (by positivity) hpow).trans ?_
  exact mul_le_mul (by linarith) (div_le_div_of_nonneg_right hu ht.le)
    (by positivity) (by positivity)

theorem far_le (hp : 0 < p) (hp' : p ≤ 1/2) (he : 0 < ε) (ht : 0 < θ) :
    (∫ z, far (ε*z) θ ∂law p) ≤ 10000*p*cap p ε θ :=
  average_far hp hp' he ht le_rfl (half_le_self he.le)

theorem half_far_le (hp : 0 < p) (hp' : p ≤ 1/2) (he : 0 < ε) (ht : 0 < θ) :
    (∫ z, far (ε*z/2) θ ∂law p) ≤ 10000*p*cap p ε θ := by
  simp_rw [mul_div_right_comm ε _ (2:ℝ)]
  exact average_far hp hp' he ht (half_le_self he.le) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Weight
end
