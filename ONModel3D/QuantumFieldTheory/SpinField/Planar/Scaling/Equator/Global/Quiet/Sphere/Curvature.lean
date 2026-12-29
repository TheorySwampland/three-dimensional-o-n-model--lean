module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Source.Sphere
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The curvature profile uses the spherical pressure evaluated at
source strength s⁻ᵈᐟ². The positive-end integral is the pressure at
that source strength, and the two growing powers become the two
finite-part subtractions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Filter MeasureTheory Set Real
open scoped Topology

def profile (F : ℝ → ℝ) (d s : ℝ) : ℝ :=
  s^(3 / 2:ℝ) * (d * s^(-(d / 2)) * deriv F (s^(-(d / 2)))) / (2*π^2)

open Peak.Curvature (density response lower HasPart)

variable {F : ℝ → ℝ} {d : ℝ}

private theorem density_response (u : ℝ) :
    density (profile F d) u = density (response F d) u / (-2*π^2) := by
  unfold density profile response
  rw [show (-2:ℝ)*π^2 = -(2*π^2) by ring, div_neg]
  ring

private theorem density_power {u : ℝ} (hu : 0 < u) :
    density (profile F d) u = d/(2*π^2) * u^(-(d / 2)-1) * deriv F (u^(-(d / 2))) := by
  unfold density profile
  calc
    _ = ((u^(3/2:ℝ) * u^(-(5/2):ℝ)) * u^(-(d/2))) * (d/(2*π^2)) *
        deriv F (u^(-(d/2))) := by ring
    _ = _ := by
      rw [← rpow_add hu, ← rpow_add hu,
        show (3/2:ℝ) + -(5/2) + -(d/2) = -(d/2)-1 by ring]
      ring

theorem integrate (hF : ContDiff ℝ 1 F) (h0 : F 0 = 0) (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (density (profile F d)) (Ioi s) ∧
      π^2 * (∫ u in Ioi s, density (profile F d) u) = F (s^(-(d/2))) := by
  have hcont := hF.continuous_deriv le_rfl
  let I := Icc (0:ℝ) (s^(-(d/2)))
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn
    (s := I) hcont.norm.continuousOn).bddAbove
  have hmag : 0 ≤ d/(2*π^2) := by positivity
  have hpow (p : ℝ) : Measurable (fun u : ℝ => u^p) := measurable_id.pow_const p
  have hmeas : Measurable (density (profile F d)) := by
    unfold density profile
    exact (((hpow _).mul ((measurable_const.mul (hpow _)).mul
      (hcont.measurable.comp (hpow _)))).div_const _).mul (hpow _)
  have hi : IntegrableOn (density (profile F d)) (Ioi s) := by
    have hbase := (integrableOn_Ioi_rpow_of_lt
      (show -(d/2)-1 < -1 by linarith only [hd]) hs).const_mul (d/(2*π^2)*C)
    refine hbase.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hs.trans hu
    have huI : u^(-(d/2)) ∈ I :=
      ⟨rpow_nonneg hu'.le _, rpow_le_rpow_of_nonpos hs hu.le (by linarith only [hd])⟩
    have hb : ‖deriv F (u^(-(d/2)))‖ ≤ C := hC (mem_image_of_mem _ huI)
    have hr : 0 ≤ u^(-(d/2)-1) := rpow_nonneg hu'.le _
    rw [density_power hu', norm_mul, norm_mul, Real.norm_of_nonneg hmag, Real.norm_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left hb (mul_nonneg hmag hr)).trans_eq (by ring)
  have hderiv (u : ℝ) (hu : u ∈ Ici s) :
      HasDerivAt (fun x : ℝ => (2 * F (x^(-(d/2)))) / (-2*π^2))
        (density (profile F d) u) u := by
    rw [density_response]
    exact (Peak.Curvature.response_deriv (fun T _ => hF.differentiable one_ne_zero T)
      (hs.trans_le hu)).div_const _
  have hlim : Tendsto (fun x : ℝ => (2 * F (x^(-(d/2)))) / (-2*π^2)) atTop (𝓝 0) := by
    have h := (hF.continuous.continuousAt (x := 0)).tendsto.comp (tendsto_rpow_neg_atTop (half_pos hd))
    simpa only [Function.comp_apply, h0, mul_zero, zero_div] using
      (h.const_mul 2).div_const (-2*π^2)
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hi hlim, zero_sub]
  field_simp [pi_pos.ne']

theorem hasPart (hF : ContDiff ℝ 1 F) (h0 : F 0 = 0) (hd : 0 < d) {f : ℝ}
    (hf : ∃ a b : ℝ, Tendsto (fun T => F T - Loop.Source.leading (1/d) a b T) atTop (𝓝 f)) :
    HasPart (profile F d) f := by
  obtain ⟨a,b,h⟩ := hf
  have ht := Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hd)
  have hcut (n : ℕ) : (lower n)^(-(d/2)) = exp (d*n) := by
    rw [lower, ← Real.exp_mul]
    congr 1
    ring
  have h₁ (n : ℕ) : (exp (d*n))^(1/d:ℝ) = exp n := by
    rw [← Real.exp_mul, mul_right_comm, mul_one_div_cancel hd.ne', one_mul]
  have h₃ (n : ℕ) : (exp (d*n))^(3*(1/d):ℝ) = exp (3*n) := by
    rw [← Real.exp_mul]
    congr 1
    field_simp [hd.ne']
  refine ⟨a/π^2, b/π^2, (h.comp ht).congr fun n => ?_⟩
  dsimp only [Function.comp_apply]
  rw [Loop.Source.leading, h₁, h₃, mul_sub, mul_sub,
    (integrate hF h0 hd (show 0 < lower n from exp_pos _)).2, hcut]
  field_simp [pi_pos.ne']
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
