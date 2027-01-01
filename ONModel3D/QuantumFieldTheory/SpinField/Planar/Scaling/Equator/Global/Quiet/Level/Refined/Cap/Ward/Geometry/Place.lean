module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Geometry.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Polar.Charge
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Height
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Polar and oblique disks both have the signed stereographic weight
of a cap. A common multiplier cancels in the balance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Sphere

open MeasureTheory Filter Real Set Metric
open EuclideanGeometry (inversion inversion_eq_center inversion_injective
  inversion_involutive hasFDerivAt_inversion)
open scoped Topology InnerProductSpace

variable {z w : ℂ} {R θ : ℝ}

open Refined.Latitude (belt widths height sum_pos width_scale widths_sin)
open Corner.Shape (angle radius_pos)
open UniqueCFT.Entropy.Sweep.ArcLoop (orbit_re orbit_im)
variable {ρ : ℝ} {p : ℝ × ℝ}

theorem polar (hρ : ρ ∈ Ioo (0:ℝ) π) (z : ℂ) :
    signed 0 (Corner.Shape.radius ρ) z = 2/sin ρ * (north ‖z‖ - cos ρ) := by
  let b := Corner.Shape.radius ρ
  have hb : 0 < b := radius_pos hρ
  have he : angle b = ρ := by
    rw [angle,Complex.norm_real,Real.norm_of_nonneg hb.le]
    unfold b Corner.Shape.radius
    rw [mul_div_cancel_left₀ _ two_ne_zero,
      arctan_tan (by linarith only [hρ.1,pi_pos]) (by linarith only [hρ.2]),
      mul_div_cancel₀ _ two_ne_zero]
  have hc := Latitude.cos_angle b
  have hs := Latitude.sin_angle b
  rw [he,Complex.norm_real,Real.norm_of_nonneg hb.le] at hc hs
  change signed 0 b z = _
  rw [signed,sub_zero,scale,hs,hc,north]
  field_simp
  ring

theorem oblique (ht : θ ∈ belt) (hρ : ρ ∈ widths) (z : ℂ) :
    signed (Level.orbit (θ,ρ) • (1:ℂ)) (2*sin ρ/(cos ρ + cos θ)) z =
      2/sin ρ * (Latitude.height θ 0 z - cos ρ) := by
  have hh := Latitude.squares ht hρ z 0
  have he : UniqueCFT.Entropy.Sweep.ArcLoop.orbit (Level.orbit (θ,ρ)) 0 =
      Level.orbit (θ,ρ) • (1:ℂ) := by
    apply Complex.ext <;> simp [orbit_re,orbit_im]
  rw [he,dist_eq_norm] at hh
  have hp := sum_pos ht hρ
  have hs := widths_sin hρ
  rw [signed,scale,Latitude.height]
  have he' := congrArg (fun v => v/(cos ρ+cos θ)) hh
  rw [mul_div_cancel_left₀ _ hp.ne'] at he'
  rw [← neg_sub,he']
  field_simp
  ring

theorem placed (hp : p ∈ Loop.patch) (hρ : ρ ∈ Ioo (0:ℝ) π)
    (h : Polar.Placed p w R ρ) :
    balance ρ (count (Level.orbit p • w) (Level.orbit p*R))
      (count (Level.orbit p • w) ((4+‖Level.orbit p • w‖^2)/(Level.orbit p*R))) = 0 := by
  have hs := sin_pos_of_pos_of_lt_pi hρ.1 hρ.2
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [smul_zero,Polar.size,mul_div_cancel₀ _ (orbit_pos hp).ne']
    exact cancel (H := fun z => north ‖z‖) mean_north (radius_pos hρ)
      (div_pos two_pos hs) (polar hρ)
  obtain ⟨θ,r⟩ := p
  rw [width_scale hp.1 hp.2]
  refine cancel (H := Latitude.height θ 0) ?_
    (div_pos (mul_pos two_pos hs) (sum_pos hp.1 hp.2)) (div_pos two_pos hs) (oblique hp.1 hp.2)
  exact fun F => (mean_height hp.1 F).trans (mean_north F)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Sphere
end
