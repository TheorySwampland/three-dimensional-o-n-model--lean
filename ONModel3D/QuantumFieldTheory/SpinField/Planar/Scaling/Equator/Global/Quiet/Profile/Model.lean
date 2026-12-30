module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Conformal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The pole reading in a conformal cluster law, for every positive
curvature. The cap has a curvature of its own, independent of that of
the source. Its reading per volume is the derivative of the spherical
free energy at the strength of the source. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter Set Real
open Critical.Interaction hiding radius
open QFTInfra.Foundation (Point radius)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Sphere
open Sphere.Probe (mean partition patch size stretch unit capTest background)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {c Δ s : ℝ}

theorem bend_pos (hs : 0 < s) : bend s ∈ Ioc (0:ℝ) 1 :=
  ⟨div_pos hs (pow_pos (side_pos s) 2),(bend_mem hs.le).2⟩

theorem bend_side (s : ℝ) : bend s*side s^2 = s := div_mul_cancel₀ _ (pow_pos (side_pos s) 2).ne'

/-- The continuum sensor at the pole. -/
@[expose] noncomputable def poleTest (Δ : ℝ) (hs : 0 < s) : RealTest :=
  Dilation.probe (unit hs) (capTest Δ (bend_pos hs))

theorem poleTest_apply (Δ : ℝ) (hs : 0 < s) (x : Point 2) : poleTest Δ hs x =
    chord s x^(-(3-Δ)) * flatWeight 3 (bend s) (side s • x) := by
  change localWeight Δ (bend s) 0 (√s • x) = _
  have hr (a : ℝ) (ha : 0 ≤ a) : radius (a • x) = a*radius x := Stress.Geometry.radius_smul ha x
  have hrs : radius (√s • x)^2 = s*radius x^2 := by rw [hr _ (sqrt_nonneg s),mul_pow,sq_sqrt hs.le]
  have hz : radius ((0 : Point 2) - √s • x)^2 = s*radius x^2 := by
    rw [zero_sub,Stress.Geometry.radius_neg]
    exact hrs
  have h0 : radius (0 : Point 2) = 0 := by simp [radius]
  have hd := (chord_pos hs.le x).ne'
  have hb := (bend_pos hs).1.ne'
  have hsb := bend_side s
  simp only [localWeight,Sphere.weight,Sphere.cap,Sphere.chord,flatWeight,sub_self,neg_zero,rpow_zero,one_mul]
  change (1+radius (√s • x)^2/4)^(-(3-Δ)) * smoothTransition (1-radius (0-√s • x)^2 /
    ((1+radius (0 : Point 2)^2/4)*(1+radius (√s • x)^2/4))/bend s) = _
  rw [hz,hrs,h0,hr _ (side_pos s).le]
  change chord s x^(-(3-Δ)) * smoothTransition (1-s*radius x^2 /
    ((1+0^2/4)*chord s x)/bend s) = _
  congr 2
  rw [show 1+bend s*(side s*radius x)^2/4 = chord s x by
    rw [mul_pow,← mul_assoc,hsb,chord],mul_pow,
    show s*radius x^2 = bend s*(side s^2*radius x^2) by rw [← mul_assoc,hsb]]
  field_simp
  ring

variable (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun x => c • x))
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (h : Scales μ Δ)
    (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure)

include hΔ h hz

private theorem reading_integral (hs : 0 < s) :
    (∫ x, (c • x) (componentTest 0 (poleTest Δ hs)) * exp (background hu hs x) ∂μ.toMeasure) =
      size Δ s * ∫ x, patch hu (bend s) 0 x * exp (size Δ s * whole hu x) ∂μ.toMeasure := by
  have he := Probe.measurable_whole hu hz
  have hf := (Lp.stronglyMeasurable (patch hu (bend s) 0)).measurable
  rw [← Probe.stretch_integral h hs (f := fun x => patch hu (bend s) 0 x *
    exp (size Δ s * whole hu x)) (by fun_prop),← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(Probe.stretch_preserving h hs).quasiMeasurePreserving.ae
    (Probe.cap_read hu hΔ (bend_pos hs))] with x hx
  have hr := Probe.stretch_read c Δ hs x (capTest Δ (bend_pos hs))
  rw [hx]
  change (c • x) (componentTest 0 (Dilation.probe (unit hs) (capTest Δ (bend_pos hs)))) *
    exp (background hu hs x) = _
  rw [← hr,mul_assoc]
  rfl

include hm

theorem pole_limit (hc : Stress.ConformalLaw (μ.map fun x => c • x) Δ) (hs : 0 < s)
    {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hr : Tendsto R atTop atTop) :
    Tendsto (fun n => (3-Δ)*(mean (μ.map fun ω => c • ω) (roundTest Δ hs.le (hR n)) (poleTest Δ hs) /
      capVolume s)) atTop (𝓝 (profile (free hu) (3-Δ) s)) := by
  have hb := bend_pos hs
  have hpart := Probe.partition_limit hu hm hΔ h hz hs hR hr
  have hnum := Probe.round_integral hu hΔ h hz hm hs hR hr (Probe.valued_mem hu (poleTest Δ hs))
  rw [reading_integral hu hΔ h hz hs] at hnum
  have hl := ((hnum.div hpart (exp_pos _).ne').div_const (capVolume s)).const_mul (3-Δ)
  have hv := capVolume_pos hs.le
  have hd := (Probe.patch_deriv hu hm hΔ hz hc (size Δ s) hb.1).deriv
  have hfm := flatMass_pos ⟨hb.1.le,hb.2⟩
  have hpow : s^(3/2:ℝ) = bend s^(3/2:ℝ)*side s^3 := by
    nth_rw 1 [← bend_side s]
    rw [mul_rpow hb.1.le (sq_nonneg _)]
    congr 1
    rw [← rpow_natCast,← rpow_mul (side_pos s).le,← rpow_natCast]
    norm_num
  have he : (3-Δ)*((size Δ s * ∫ x, patch hu (bend s) 0 x * exp (size Δ s * whole hu x) ∂μ.toMeasure) /
      exp (free hu (size Δ s)) / capVolume s) = profile (free hu) (3-Δ) s := by
    change _ = s^(3/2:ℝ)*((3-Δ)*size Δ s*deriv (free hu) (size Δ s))/(2*π^2)
    rw [hd,weight_volume,capMass_scale hb,hpow,capVolume]
    have h₁ := (rpow_pos_of_pos hb.1 (3/2:ℝ)).ne'
    have h₂ := (side_pos s).ne'
    have h₃ := (exp_pos (free hu (size Δ s))).ne'
    field_simp
  rw [he] at hl
  exact hl.congr fun n => by rw [Probe.mean_map]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
