module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Tube
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Ring

/-! Rescale the genuine joint spectral tube without a normalization
condition on either endpoint. Its error decays in the number of
microscopic time steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null

open MeasureTheory StatisticalMechanics Complex
open NonGaussian (betaChi)
open Equator.Loop.Time
open Light.Plane (Whole forward)
open Lower.Corner (Full Room)
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum (across)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p η R : ℝ}

private theorem scaled_room {z : Triple} (hz : z ∈ tube p) (hR : 0 < R) :
    Room p ((R:ℂ)*z.1) ((R:ℂ)*z.2.1) ((R:ℂ)*z.2.2) := by
  change p * Real.sqrt (z.2.1.im^2 + z.2.2.im^2) < z.1.re at hz
  simp only [Room,mul_im,mul_re,ofReal_im,ofReal_re,zero_mul,add_zero,sub_zero]
  rw [mul_pow,mul_pow,← mul_add,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hR.le,
    mul_left_comm p]
  exact mul_le_mul_of_nonneg_left hz.le hR.le

private theorem normal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : ‖NormedSpace.normalize x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact le_of_eq (NormedSpace.norm_normalize hx)

private theorem scale_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) (A : H →L[ℂ] H) :
    ((‖x‖*‖y‖ : ℝ):ℂ) * ⟪NormedSpace.normalize x,A (NormedSpace.normalize y)⟫_ℂ =
      ⟪x,A y⟫_ℂ := by
  have h (v : H) : (‖v‖:ℂ) • NormedSpace.normalize v = v := by
    rw [Complex.coe_smul,NormedSpace.norm_smul_normalize]
  calc
    _ = ⟪(‖x‖:ℂ) • NormedSpace.normalize x,A ((‖y‖:ℂ) • NormedSpace.normalize y)⟫_ℂ := by
      rw [map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,ofReal_mul,mul_assoc]
    _ = _ := by rw [h,h]

def meshPoint (R : ℝ) (v : Site) : Triple :=
  (↑((v 0 : ℝ) / R), ↑((v 2 : ℝ) / R), ↑((v 1 : ℝ) / R))

private theorem unscale {v : ℤ} (hR : 0 < R) : (R:ℂ) * (((v:ℝ)/R:ℝ):ℂ) = (v:ℂ) := by
  rw [ofReal_div,ofReal_intCast,mul_div_cancel₀ _ (ofReal_ne_zero.mpr hR.ne')]

theorem rescale_full (hν : IsFreeBoundaryState betaChi ν)
    (h : Full hν p η) (hR : 0 < R) (x y : Whole ν) :
    ∃ f : Triple → ℂ, DifferentiableOn ℂ f (tube p) ∧
      (∀ z ∈ tube p, ‖f z‖ ≤ ‖x‖*‖y‖) ∧
      ∀ v : Site, 0 ≤ v 0 → ‖f (meshPoint R v) - ⟪x,Recovery.Plane.Cone.spatial hν (across 0 v) (by simp)
        ((forward hν ^ (v 0).toNat) y)⟫_ℂ‖ ≤ ‖x‖*‖y‖ * Real.exp (-(v 0:ℝ)*η) := by
  obtain ⟨F,hF,he⟩ := h _ _ (normal x) (normal y)
  let c : ℂ := ↑(‖x‖*‖y‖)
  have hc : ‖c‖ = ‖x‖*‖y‖ := by
    rw [show c = ((‖x‖*‖y‖:ℝ):ℂ) from rfl,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine ⟨fun z => c * F ((R:ℂ)*z.1,(R:ℂ)*z.2.1,(R:ℂ)*z.2.2),?_,?_,?_⟩
  · exact (differentiable_const c |>.mul (hF.entire.comp (by fun_prop))).differentiableOn
  · intro z hz
    rw [norm_mul,hc]
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (hF.bound _ _ _ (scaled_room hz hR))
  · intro v hv
    simp only [meshPoint,unscale hR]
    let A := Recovery.Plane.Cone.spatial hν (across 0 v) (by simp) * (forward hν ^ (v 0).toNat)
    change ‖c * F _ - ⟪x,A y⟫_ℂ‖ ≤ _
    have hs : c * ⟪NormedSpace.normalize x,A (NormedSpace.normalize y)⟫_ℂ = ⟪x,A y⟫_ℂ :=
      scale_inner x y A
    rw [← hs,← mul_sub,norm_mul,hc]
    exact mul_le_mul_of_nonneg_left (he v hv) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Null
