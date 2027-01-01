module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Contract.Patch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Conformal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import Mathlib.Tactic.FieldSimp

/-! The volume of the pole sensor cancels its patch size at every
admissible contraction. The resulting profile is independent of L. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Contract

open Critical Critical.Interaction NonGaussian MeasureTheory Filter Set Real
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Sphere
open Sphere.Probe (mean partition patch size)
open scoped Topology

variable {μ : FieldLaw 2} {c Δ s L : ℝ}

variable (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun x => c • x))
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (h : Scales μ Δ)
    (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure)

include hΔ h hz

include hm

theorem pole_limit (hc : Stress.ConformalLaw (μ.map fun x => c • x) Δ) (hs : 0 < s)
    (hL : side s ≤ L)
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hr : Tendsto R atTop atTop) :
    Tendsto (fun n => (3-Δ)*(mean (μ.map fun ω => c • ω) (roundTest Δ hs.le (hR n)) (poleTest Δ hs hL) /
      capVolume s L)) atTop (𝓝 (profile (free hu) (3-Δ) s)) := by
  have hb := curvature hs hL
  have hpart := Probe.partition_limit hu hm hΔ h hz hs hR hr
  have hnum := Probe.round_integral hu hΔ h hz hm hs hR hr (Probe.valued_mem hu (poleTest Δ hs hL))
  rw [reading_integral hu hΔ h hz hs hL] at hnum
  have hl := ((hnum.div hpart (exp_pos _).ne').div_const (capVolume s L)).const_mul (3-Δ)
  have hd := (Probe.patch_deriv hu hm hΔ hz hc (size Δ s) hb.1).deriv
  have hfm := flatMass_pos ⟨hb.1.le,hb.2⟩
  have hpow : s^(3/2:ℝ) = (s/L^2)^(3/2:ℝ)*L^3 := by
    nth_rw 1 [← curvature_mul hL]
    rw [mul_rpow hb.1.le (sq_nonneg _)]
    congr 1
    rw [← rpow_natCast,← rpow_mul (length_pos hL).le,← rpow_natCast]
    norm_num
  have he : (3-Δ)*((size Δ s * ∫ x, patch hu (s/L^2) 0 x * exp (size Δ s * whole hu x) ∂μ.toMeasure) /
      exp (free hu (size Δ s)) / capVolume s L) = profile (free hu) (3-Δ) s := by
    change _ = s^(3/2:ℝ)*((3-Δ)*size Δ s*deriv (free hu) (size Δ s))/(2*π^2)
    rw [hd,weight_volume,capMass_scale hb,hpow,capVolume]
    have h₁ := (rpow_pos_of_pos hb.1 (3/2:ℝ)).ne'
    have h₂ := (length_pos hL).ne'
    have h₃ := (exp_pos (free hu (size Δ s))).ne'
    field_simp
  rw [he] at hl
  exact hl.congr fun n => by rw [Probe.mean_map]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Contract
end
