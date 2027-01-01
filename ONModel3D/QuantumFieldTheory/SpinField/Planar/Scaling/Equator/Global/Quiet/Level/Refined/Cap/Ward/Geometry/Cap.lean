module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Geometry.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Flux
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Integrating either part of the signed height difference gives
the two cap weights with a common area normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Sphere

open MeasureTheory Filter Real Set Metric
open EuclideanGeometry (inversion inversion_eq_center inversion_injective
  inversion_involutive hasFDerivAt_inversion)
open scoped Topology InnerProductSpace

variable {z w : ℂ} {R θ : ℝ}

variable {a k ρ : ℝ}

private theorem top (ha : a ∈ Icc (-1:ℝ) 1) :
    (∫ t in Ioo (-1:ℝ) 1, max (t-a) 0) = (1-a)^2/2 := by
  let F := fun t : ℝ => max (t-a) 0
  have hc : Continuous F := by unfold F; fun_prop
  have hl : (∫ t in (-1:ℝ)..a, F t) = ∫ _ in (-1:ℝ)..a, (0:ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le ha.1] at ht
    exact max_eq_right (sub_nonpos.mpr ht.2)
  have hu : (∫ t in a..1, F t) = ∫ t in a..1, t-a := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le ha.2] at ht
    exact max_eq_left (sub_nonneg.mpr ht.1)
  change (∫ t in Ioo (-1:ℝ) 1, F t) = _
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) a)
      (hc.intervalIntegrable a 1),hl,hu,intervalIntegral.integral_sub
      (continuous_id'.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul]
  ring

private theorem bottom (ha : a ∈ Icc (-1:ℝ) 1) :
    (∫ t in Ioo (-1:ℝ) 1, max (a-t) 0) = (1+a)^2/2 := by
  let F := fun t : ℝ => max (a-t) 0
  have hc : Continuous F := by unfold F; fun_prop
  have hl : (∫ t in (-1:ℝ)..a, F t) = ∫ t in (-1:ℝ)..a, a-t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le ha.1] at ht
    exact max_eq_left (sub_nonneg.mpr ht.2)
  have hu : (∫ t in a..1, F t) = ∫ _ in a..1, (0:ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le ha.2] at ht
    exact max_eq_right (sub_nonpos.mpr ht.1)
  change (∫ t in Ioo (-1:ℝ) 1, F t) = _
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) a)
      (hc.intervalIntegrable a 1),hl,hu,intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _) (continuous_id'.intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul]
  ring

def signed (w : ℂ) (R : ℝ) (z : ℂ) := (R^2 - ‖z-w‖^2) / R * scale z

def count (w : ℂ) (R : ℝ) := mean fun z => max (signed w R z) 0

theorem turn_signed (h : z ≠ w) (hR : 0 < R) :
    signed w ((4+‖w‖^2)/R) (turn w z) = -signed w R z := by
  have he : scale (turn w z) = scale z / ratio w z := by
    rw [eq_div_iff (ratio_pos h).ne',mul_comm,invariant h]
  rw [signed,signed,turn_distance,he,ratio]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  field_simp
  ring

theorem other (w : ℂ) (hR : 0 < R) :
    count w ((4+‖w‖^2)/R) = mean fun z => max (-signed w R z) 0 := by
  rw [count,transport w]
  refine integral_congr_ae ?_
  filter_upwards [volume.ae_ne w] with z hz
  dsimp only [Function.comp_apply]
  rw [turn_signed hz hR]

theorem cancel {H : ℂ → ℝ}
    (hH : ∀ F : ℝ → ℝ, mean (F ∘ H) = 2*area * ∫ t in Ioo (-1:ℝ) 1, F t)
    (hR : 0 < R) (hk : 0 < k) (he : ∀ z, signed w R z = k*(H z-cos ρ)) :
    balance ρ (count w R) (count w ((4+‖w‖^2)/R)) = 0 := by
  have ha : cos ρ ∈ Icc (-1:ℝ) 1 := ⟨neg_one_le_cos _,cos_le_one _⟩
  have h₁ := hH (fun t => k * max (t-cos ρ) 0)
  have h₂ := hH (fun t => k * max (cos ρ-t) 0)
  rw [integral_const_mul,top ha] at h₁
  rw [integral_const_mul,bottom ha] at h₂
  have e₁ : count w R = 2*area * (k*((1-cos ρ)^2/2)) := by
    refine Eq.trans ?_ h₁
    apply congrArg mean
    funext z
    simp only [he,Function.comp_apply,mul_max_of_nonneg _ _ hk.le,mul_zero]
  have e₂ : count w ((4+‖w‖^2)/R) = 2*area * (k*((1+cos ρ)^2/2)) := by
    refine (other w hR).trans (Eq.trans ?_ h₂)
    apply congrArg mean
    funext z
    simp only [he,Function.comp_apply,mul_max_of_nonneg _ _ hk.le,mul_zero,
      ← mul_neg,neg_sub]
  rw [balance,e₁,e₂]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Sphere
end
