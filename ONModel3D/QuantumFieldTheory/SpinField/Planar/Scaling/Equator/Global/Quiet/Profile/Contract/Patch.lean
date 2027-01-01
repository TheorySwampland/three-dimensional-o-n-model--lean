module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Contract.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Conformal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The expectation with a pole test of inverse width L is a
single patch integral after stretching by the source radius. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Contract

open Critical NonGaussian MeasureTheory Filter Set Real
open Critical.Interaction hiding radius
open QFTInfra.Foundation (Point radius)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Sphere
open Sphere.Probe (mean partition patch size stretch unit capTest background)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {c Δ s L : ℝ}

/-- The continuum sensor at the pole. -/
noncomputable def poleTest (Δ : ℝ) (hs : 0 < s) (hL : side s ≤ L) : RealTest :=
  Dilation.probe (unit hs) (capTest Δ (curvature hs hL))

theorem poleTest_apply (Δ : ℝ) (hs : 0 < s) (hL : side s ≤ L) (x : Point 2) : poleTest Δ hs hL x =
    chord s x^(-(3-Δ)) * flatWeight 3 (s/L^2) (L • x) := by
  change localWeight Δ (s/L^2) 0 (√s • x) = _
  have hr (a : ℝ) (ha : 0 ≤ a) : radius (a • x) = a*radius x := Stress.Geometry.radius_smul ha x
  have hrs : radius (√s • x)^2 = s*radius x^2 := by rw [hr _ (sqrt_nonneg s),mul_pow,sq_sqrt hs.le]
  have hz : radius ((0 : Point 2) - √s • x)^2 = s*radius x^2 := by
    rw [zero_sub,Stress.Geometry.radius_neg]
    exact hrs
  have h0 : radius (0 : Point 2) = 0 := by simp [radius]
  have hd := (chord_pos hs.le x).ne'
  have hb := (curvature hs hL).1.ne'
  have hsb := curvature_mul hL
  have hL₀ := (length_pos hL).ne'
  simp only [localWeight,Sphere.weight,Sphere.cap,Sphere.chord,flatWeight,sub_self,neg_zero,rpow_zero,one_mul]
  change (1+radius (√s • x)^2/4)^(-(3-Δ)) * smoothTransition (1-radius (0-√s • x)^2 /
    ((1+radius (0 : Point 2)^2/4)*(1+radius (√s • x)^2/4))/(s/L^2)) = _
  rw [hz,hrs,h0,hr _ (length_pos hL).le]
  change chord s x^(-(3-Δ)) * smoothTransition (1-s*radius x^2 /
    ((1+0^2/4)*chord s x)/(s/L^2)) = _
  congr 2
  rw [show 1+(s/L^2)*(L*radius x)^2/4 = chord s x by
    rw [mul_pow,← mul_assoc,hsb,chord],mul_pow,
    show s*radius x^2 = (s/L^2)*(L^2*radius x^2) by rw [← mul_assoc,hsb]]
  field_simp
  ring

variable (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun x => c • x))
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (h : Scales μ Δ)
    (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure)

include hΔ h hz

theorem reading_integral (hs : 0 < s) (hL : side s ≤ L) :
    (∫ x, (c • x) (componentTest 0 (poleTest Δ hs hL)) * exp (background hu hs x) ∂μ.toMeasure) =
      size Δ s * ∫ x, patch hu (s/L^2) 0 x * exp (size Δ s * whole hu x) ∂μ.toMeasure := by
  have he := Probe.measurable_whole hu hz
  have hf := (Lp.stronglyMeasurable (patch hu (s/L^2) 0)).measurable
  rw [← Probe.stretch_integral h hs (f := fun x => patch hu (s/L^2) 0 x *
    exp (size Δ s * whole hu x)) (by fun_prop),← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(Probe.stretch_preserving h hs).quasiMeasurePreserving.ae
    (Probe.cap_read hu hΔ (curvature hs hL))] with x hx
  have hr := Probe.stretch_read c Δ hs x (capTest Δ (curvature hs hL))
  rw [hx]
  change (c • x) (componentTest 0 (Dilation.probe (unit hs) (capTest Δ (curvature hs hL)))) *
    exp (background hu hs x) = _
  rw [← hr,mul_assoc]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Contract
end
