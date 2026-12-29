module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Increment.Dimension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Increment.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Report

/-! After conversion to physical length, each translation or kernel
error retains one full report width, uniformly over the exterior word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment

open Critical NonGaussian Filter Stress.Fixed.Construction
open Equator.Peak.Wall (terminal)
open Common.Stokes (predictionRadius)
open Speed (spacing error)
open Thermal.Dose.Transport (magnet magnet_pos)
open Response (mesh mesh_val)
open Mesh (Parameters)

variable {ν : Mesh.Grid.Law} {α κ ξ σ : ℝ}

theorem velocity_cost (hν : IsFreeBoundaryState betaChi ν) (hp : Parameters α κ)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    (m : ℕ) {C : ℝ} (hC : 0 < C) (p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let r := ⌈8*((n:ℝ)*h)⌉₊+1
      let L := predictionRadius ξ σ t
      let u := error ξ t ^ σ
      let M := horizon (spacing t) u
      let Z := (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh n)).val
      C * (Z * magnet ν L)^m * ((M:ℝ)*r/(L:ℝ)^2) ≤ error ξ t ^ p := by
  have hc := absorb hν hp hξ hξ₁ hσ hδ m 2
    (show 0 < C * 800 by positivity) (-2) p
  filter_upwards [hc,dimension hξ hξ₁ hσ,eventually_grid hp hξ hξ₁ hσ hδ]
    with t ht hd hg
  intro n h r L u M Z
  have hz : 0 < Z := (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh n)).property
  have hm := magnet_pos hν (show 0 < L from lt_of_lt_of_le (by decide : 0 < 2) hg.1)
  have hu : 0 < u := Real.rpow_pos_of_pos (Speed.error_pos ξ t) σ
  refine le_trans (multiply hC (mul_pos hz hm).le m ?_) ht
  refine (div_le_div_of_nonneg_right
    (mul_le_mul hd.2.2.1 hg.2.2.1 (by positivity) (by positivity)) (by positivity)).trans_eq ?_
  rw [Real.rpow_neg hu.le, Real.rpow_two]
  ring

theorem strain_cost (hν : IsFreeBoundaryState betaChi ν) (hp : Parameters α κ)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    (m : ℕ) {C : ℝ} (hC : 0 < C) (p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let r := ⌈8*((n:ℝ)*h)⌉₊+1
      let L := predictionRadius ξ σ t
      let u := error ξ t ^ σ
      let M := horizon (spacing t) u
      let Z := (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh n)).val
      C * (Z * magnet ν L)^m *
          (((box M).card:ℝ) * r * u^(-13:ℝ) / (L:ℝ)^4) ≤ error ξ t ^ p := by
  have hc := absorb hν hp hξ hξ₁ hσ hδ m 4
    (show 0 < C * (240^3 * 10) by positivity) (-19) p
  filter_upwards [hc,dimension hξ hξ₁ hσ,eventually_grid hp hξ hξ₁ hσ hδ]
    with t ht hd hg
  intro n h r L u M Z
  have hz : 0 < Z := (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh n)).property
  have hm := magnet_pos hν (show 0 < L from lt_of_lt_of_le (by decide : 0 < 2) hg.1)
  have hu : 0 < u := Real.rpow_pos_of_pos (Speed.error_pos ξ t) σ
  refine le_trans (multiply hC (mul_pos hz hm).le m ?_) ht
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hd.2.2.2 hg.2.2.1 (by positivity) (by positivity)) (by positivity))
    (by positivity)).trans_eq ?_
  rw [Real.rpow_neg hu.le, Real.rpow_ofNat, Real.rpow_neg hu.le, Real.rpow_ofNat]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem kernel_cost (hν : IsFreeBoundaryState betaChi ν) (hp : Parameters α κ)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    (m : ℕ) {C : ℝ} (hC : 0 < C) (p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let L := predictionRadius ξ σ t
      let u := error ξ t ^ σ
      let M := horizon (spacing t) u
      let Z := (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh n)).val
      C * (Z * magnet ν L)^m *
          ((mesh n).val * M * ((n:ℝ)⁻¹ * h ^ (-2:ℝ))) ≤ error ξ t ^ p := by
  have hc := absorb hν hp hξ hξ₁ hσ hδ m 0
    (show 0 < C * 80 by positivity) (-2) p
  filter_upwards [hc,dimension hξ hξ₁ hσ,eventually_grid hp hξ hξ₁ hσ hδ,
    Equator.Peak.Wall.tendsto_terminal.eventually
      (Interpolation.spacing_rpow hp (by norm_num : (0:ℝ) ≤ 2))]
    with t ht hd hg hs
  intro n h L u M Z
  have hz : 0 < Z := (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh n)).property
  have hm := magnet_pos hν (show 0 < L from lt_of_lt_of_le (by decide : 0 < 2) hg.1)
  have hu : 0 < u := Real.rpow_pos_of_pos (Speed.error_pos ξ t) σ
  refine le_trans (multiply hC (mul_pos hz hm).le m ?_) ht
  have hh : 0 < h := reportScale_pos ..
  refine (mul_le_mul hd.2.1 hs (by positivity) (by positivity)).trans_eq ?_
  rw [pow_zero, Real.rpow_neg hu.le, Real.rpow_two]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment
