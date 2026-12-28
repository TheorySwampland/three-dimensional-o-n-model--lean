module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Collinear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Channel

/-! The antisymmetric single-leg state has a nonzero matrix
element at energy one above the magnetic threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open Stress.Fusion.Odd
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {x : Point 2} {i j k : Fin 3}

open Neutral.Angular (response slope)

private theorem slope_pair (q Δ : ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ * ((1 - q*t)^(-(2*Δ)) - (1 - -(q*t))^(-(2*Δ))))
      (𝓝[>] 0) (𝓝 (4 * Δ * q)) := by
  have h₁ : HasDerivAt (response 1 (-(2*Δ))) (-(-(2*Δ))*1) (q*0) := by
    simpa only [mul_zero] using slope 1 (-(2*Δ))
  have h₂ : HasDerivAt (response 1 (-(2*Δ))) (-(-(2*Δ))*1) (-(q*0)) := by
    simpa only [mul_zero,neg_zero] using slope 1 (-(2*Δ))
  have h := (hasDerivAt_id' (0:ℝ)).const_mul q
  have ha := ((h₁.comp 0 h).sub (h₂.comp 0 h.neg)).tendsto_slope_zero_right
  rw [show -(-(2*Δ))*1 * (q*1) - -(-(2*Δ))*1 * -(q*1) = 4*Δ*q by ring] at ha
  refine ha.congr fun t => ?_
  simp only [Function.comp_apply,Pi.sub_apply,Pi.neg_apply,Neutral.Angular.response,
    zero_add,mul_zero,neg_zero,sub_self,sub_zero,smul_eq_mul,one_mul]

theorem Geometry.slope (h : Geometry K Δ) (hx : x ≠ 0) (hx' : radius x < 1) :
    Tendsto (fun t => ⟪pole K Δ x,normalized (magneticExtension K) Δ (Δ+1) t
      (pole K Δ x - pole K Δ (-x))⟫_ℝ)
      (𝓝[>] 0) (𝓝 (4 * Δ * radius x ^ 2)) := by
  refine (slope_pair (radius x ^ 2) Δ).congr' ?_
  filter_upwards [Layer.eventually_unit] with t ht
  have h₁ := h.pair_read hx hx' ht true
  have h₂ := h.pair_read hx hx' ht false
  simp only [signed,Bool.false_eq_true,ite_true,ite_false] at h₁ h₂
  rw [← h₁,← h₂,← inner_sub_right,← map_sub]
  simp only [normalized,smul_apply,real_inner_smul_right,Real.rpow_add ht.1,
    Real.rpow_one,mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg
end
