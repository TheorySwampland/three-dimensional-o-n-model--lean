module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Volume

/-! At a common prediction radius the magnetic legs, the derivatives
and the radius ratios cost only fixed powers of the cutoff. One
report width absorbs all of them. -/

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

theorem absorb (hν : IsFreeBoundaryState betaChi ν) (hp : Parameters α κ)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    (m k : ℕ) {C : ℝ} (hC : 0 < C) (d p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let L := predictionRadius ξ σ t
      let u := error ξ t ^ σ
      let Z := (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh n)).val
      C * (Z * magnet ν L)^m * (((n:ℝ)/L)^k * u^d * h) ≤ error ξ t^p := by
  obtain ⟨B,hB,hb⟩ := Common.Stokes.normalized hν
  have he := Common.Stokes.negligible hp hξ hδ zero_lt_one
    (show 0 < C * (B*128)^m * 128^k by positivity)
    0 0 ((-(2*σ))*m + (-(2*σ))*k + σ*d) p
  filter_upwards [he,Common.Stokes.radius_bounds hξ hξ₁ hσ] with t ht hl
  intro n h L u Z
  have hL : 1 ≤ L := le_trans (by decide : 1 ≤ 2) hl.1
  have hu := Speed.error_pos ξ t
  have hh : 0 < h := reportScale_pos ..
  have hz : 0 < Z := (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh n)).property
  have hm := magnet_pos hν hL
  have ha := (hb hL hl.2.1).trans (mul_le_mul_of_nonneg_left hl.2.2 hB.le)
  have hw := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hu σ) d
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg hz.le hm.le) ha m) hC.le) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl.2.2 k) hw.le) hh.le)
      (by positivity) (by positivity)).trans ?_
  simp only [Real.rpow_zero, mul_one, Real.rpow_one] at ht
  refine le_trans (le_of_eq ?_) ht
  rw [Real.rpow_add hu,Real.rpow_add hu,Real.rpow_mul_natCast hu.le,
    Real.rpow_mul_natCast hu.le,Real.rpow_mul hu.le]
  unfold h n
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment
