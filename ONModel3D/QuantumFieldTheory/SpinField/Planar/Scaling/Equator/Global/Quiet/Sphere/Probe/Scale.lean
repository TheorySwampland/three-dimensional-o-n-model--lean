module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Action
import Mathlib.Tactic.Ring

/-! Enlarge the observed cap to a fixed physical ball. Its amplitude
is the reciprocal source strength under the same change of scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Critical.Interaction MeasureTheory Filter Real Set
open Thermal.Bond.Single (field preserves reciprocalScale)
open scoped Topology

variable {μ : FieldLaw 2} {c Δ s : ℝ}

def size (Δ s : ℝ) : ℝ := s ^ (-((3-Δ)/2))

def unit (hs : 0 < s) : Spacing := ⟨sqrt s,sqrt_pos.mpr hs⟩

def stretch (Δ : ℝ) (hs : 0 < s) : Field 2 →L[ℝ] Field 2 :=
  field Δ (reciprocalScale (unit hs))

theorem stretch_preserving (h : Scales μ Δ) (hs : 0 < s) :
    MeasurePreserving (stretch Δ hs) μ.toMeasure μ.toMeasure :=
  preserves h _

theorem stretch_integral (h : Scales μ Δ) (hs : 0 < s) {f : Field 2 → ℝ}
    (hf : Measurable f) :
    (∫ x, f (stretch Δ hs x) ∂μ.toMeasure) = ∫ x, f x ∂μ.toMeasure := by
  have h₁ := stretch_preserving h hs
  rw [← integral_map h₁.measurable.aemeasurable hf.aestronglyMeasurable,h₁.map_eq]

theorem stretch_read (c Δ : ℝ) (hs : 0 < s) (x : Field 2) (f : RealTest) :
    size Δ s * (c • stretch Δ hs x) (componentTest 0 f) =
      (c • x) (componentTest 0 (Dilation.probe (unit hs) f)) := by
  have he : Dilation.pull (reciprocalScale (reciprocalScale (unit hs)))
      (componentTest 0 f) = componentTest 0 (Dilation.probe (unit hs) f) := by
    apply SchwartzMap.ext
    intro y
    change componentTest (N := 2) 0 f ((sqrt s)⁻¹⁻¹ • y) = componentTest 0 f (sqrt s • y)
    rw [inv_inv]
  change size Δ s * (c * ((sqrt s)⁻¹ ^ (Δ-3) * x (Dilation.pull (reciprocalScale
    (reciprocalScale (unit hs))) (componentTest 0 f)))) = c * x _
  have ht : size Δ s * ((sqrt s)⁻¹ ^ (Δ-3)) = 1 := by
    rw [size,inv_rpow (sqrt_nonneg _),sqrt_eq_rpow,← rpow_mul hs.le,
      show (1/2:ℝ)*(Δ-3) = -((3-Δ)/2) by ring,mul_inv_cancel₀ (rpow_pos_of_pos hs _).ne']
  rw [he,mul_left_comm (size Δ s),← mul_assoc (size Δ s),ht,one_mul]

def capTest (Δ : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : RealTest :=
  (localWeight_compact Δ hs).toSchwartzMap (smooth_localWeight Δ s 0)

theorem cap_rescaled (Δ : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    Dilation.probe (unit hs.1) (capTest Δ hs) = flatTest Δ ⟨hs.1.le,hs.2⟩ := by
  apply SchwartzMap.ext
  exact fun x => localWeight_scale Δ hs.1 x

def sensor (c Δ : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (x : Field 2) :=
  (c • x) (componentTest 0 (flatTest Δ hs))

theorem cap_read (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hs : s ∈ Ioc (0:ℝ) 1) :
    ⇑(patch hu s 0) =ᵐ[μ.toMeasure] fun x => (c • x) (componentTest 0 (capTest Δ hs)) := by
  have hf : Reads hu (localWeight Δ s 0) (valued hu (capTest Δ hs)) :=
    ⟨fun _ => capTest Δ hs,⟨fun _ => below_local Δ s 0,
      .of_forall fun _ => tendsto_const_nhds⟩,tendsto_const_nhds⟩
  rw [(reads_patch hu hΔ s 0).unique hf hΔ]
  exact valued_ae hu _

theorem patch_rescaled (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (h : Scales μ Δ) (hs : s ∈ Ioc (0:ℝ) 1) :
    ∀ᵐ x ∂μ.toMeasure, size Δ s * patch hu s 0 (stretch Δ hs.1 x) =
      sensor c Δ ⟨hs.1.le,hs.2⟩ x := by
  filter_upwards [(stretch_preserving h hs.1).quasiMeasurePreserving.ae
    (cap_read hu hΔ hs)] with x hx
  rw [hx,stretch_read,cap_rescaled]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
