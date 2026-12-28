module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Size

/-! After the local wall gain, both Taylor corrections carry a
positive power of the microscopic fraction. This power pays every
fixed derivative loss and every exterior magnetic leg. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical Filter Stress.Fixed.Construction
open Equator.Peak.Wall (terminal)
open Speed (error)
open Mesh (Parameters depth)
open Response.Root (Scale)
open Response.Local (cost width gain_cost)

variable {α κ ξ σ A h C K ε d : ℝ} {n L j : ℕ}

private theorem cost_algebra (s : Scale n A h) (hC : 0 < C) (hK : 0 < K)
    (hd : 0 < d) (he : d+(j:ℝ) = 3+ε) {u : ℝ} (hu : 0 < u)
    (hz : (n:ℝ)/L ≤ 128 * u ^ (-(2*σ))) (m : ℕ) (P : ℝ) :
    C * ((n:ℝ)/L)^m * ((reportBox n A h:ℝ)/L)^d *
        cost j A (K*(u^σ)^(-P)) 24 h ≤
      (C * 128^m * 13184^d * K) * u^((-(2*σ))*m + (-(2*σ))*d + σ*(-P)) *
        (h^ε * depth A h ^ (24+(3+ε))) := by
  have h₁ := s.spacing
  have h₂ := zero_lt_one.trans_le s.depth
  have hw : 0 < width A h := mul_pos h₁ h₂
  have hc : 0 < cost j A (K*(u^σ)^(-P)) 24 h := by unfold cost; positivity
  have hr : 0 < 13184 * u ^ (-(2*σ)) := by positivity
  have hv := Real.rpow_le_rpow (by positivity) (ratio s hz) hd.le
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz m) hC.le)
      hv (by positivity) (by positivity)) hc.le).trans_eq ?_
  rw [gain_cost h₁ h₂ hr _ _ _ he,mul_pow (128:ℝ),Real.mul_rpow (by norm_num) (by positivity)]
  rw [Real.rpow_add hu,Real.rpow_add hu,Real.rpow_mul_natCast hu.le,Real.rpow_mul hu.le,
    Real.rpow_mul hu.le]
  ring

theorem wall_cost (hp : Parameters α κ) (hA : 0 ≤ A)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ)
    (hC : 0 < C) (hK : 0 < K) (hd : 0 < d) (hε : 0 < ε) (he : d+(j:ℝ) = 3+ε)
    (m : ℕ) (P p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let L := predictionRadius ξ σ t
      C * ((n:ℝ)/L)^m * ((reportBox n A h:ℝ)/L)^d *
        cost j A (K*(error ξ t^σ)^(-P)) 24 h ≤ error ξ t ^ p := by
  have hc := negligible hp hξ hδ hε
    (show 0 < C * 128^m * 13184^d * K by positivity)
    A (24+(3+ε)) ((-(2*σ))*m + (-(2*σ))*d + σ*(-P)) p
  filter_upwards [hc,scale hp hA,radius_bounds hξ hξ₁ hσ] with t h hs hr
  exact (cost_algebra hs hC hK hd he (Speed.error_pos ξ t) hr.2.2 m P).trans h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
