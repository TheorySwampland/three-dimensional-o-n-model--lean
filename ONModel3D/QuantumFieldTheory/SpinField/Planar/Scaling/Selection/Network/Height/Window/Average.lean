module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint.Motion
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.SecondDifference
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! Average a cylinder over small translations with a smooth weight.
The result is again an admissible reading, its values have second
differences of quadratic size, and its state is as close to the
original one as desired. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window

open Critical MeasureTheory Filter QFTInfra.Foundation
open Equator.Rigid (normalizedLaw)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Strong.Magnetic (info info_le evaluate)
open Letter.Packet.Field.Radial (System Ambient)
open Letter.Packet.Field.Annulus (move move_add move_zero measurable_move move_preserving)
open scoped Topology

/-- A smooth probability weight on the ball of radius d. -/
structure Weight (d : ℝ) where
  f : RealTest
  compact : HasCompactSupport ⇑f
  nonneg : ∀ v, 0 ≤ f v
  total : ∫ v, f v = 1
  small : ∀ v, f v ≠ 0 → ‖v‖ ≤ d

theorem exists_weight {d : ℝ} (hd : 0 < d) : Nonempty (Weight d) := by
  let b : ContDiffBump (0 : Point 2) := ⟨d/2,d,by positivity,by linarith⟩
  refine ⟨⟨(b.hasCompactSupport_normed (μ := volume)).toSchwartzMap b.contDiff_normed,
    b.hasCompactSupport_normed,fun v => b.nonneg_normed v,b.integral_normed,fun v hv => ?_⟩⟩
  have h : v ∈ Function.support (b.normed volume) := hv
  rw [b.support_normed_eq] at h
  exact (mem_ball_zero_iff.mp h).le

def average {d : ℝ} (w : Weight d) (Y : Field 2 → ℝ) (ω : Field 2) : ℝ :=
  ∫ v, w.f v * Y (move v ω)

namespace Weight

variable {d : ℝ} (w : Weight d)

private theorem integrable : Integrable ⇑w.f :=
  w.f.continuous.integrable_of_hasCompactSupport w.compact

/-- The square of a weighted mean is at most the mean of the square. -/
theorem square {g : Point 2 → ℝ} (hg : Measurable g) {C : ℝ} (hb : ∀ v, |g v| ≤ C) :
    (∫ v, w.f v * g v)^2 ≤ ∫ v, w.f v * g v^2 := by
  let m := ∫ v, w.f v * g v
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  have h₁ : Integrable (fun v => w.f v * g v) :=
    w.integrable.mul_bdd (c := C) hg.aestronglyMeasurable (.of_forall hb)
  have h₂ : Integrable (fun v => w.f v * g v^2) :=
    w.integrable.mul_bdd (c := C^2) (hg.pow_const 2).aestronglyMeasurable (.of_forall fun v => by
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb v) 2)
  have h₀ : 0 ≤ ∫ v, w.f v * (g v - m)^2 :=
    integral_nonneg fun v => mul_nonneg (w.nonneg v) (sq_nonneg _)
  have he : (∫ v, w.f v * (g v - m)^2) = (∫ v, w.f v * g v^2) - m^2 := by
    have hp (v) : w.f v * (g v - m)^2 =
        w.f v * g v^2 - 2*m*(w.f v * g v) + m^2 * w.f v := by ring
    simp only [hp]
    have e₁ := integral_add (h₂.sub (h₁.const_mul (2*m))) (w.integrable.const_mul (m^2))
    have e₂ := integral_sub h₂ (h₁.const_mul (2*m))
    simp only [Pi.sub_apply] at e₁
    rw [e₁,e₂,integral_const_mul,integral_const_mul,w.total]
    change _ - 2*m*m + m^2*1 = _
    ring
  linarith only [h₀,he]

end Weight

variable {V : Set (Point 2)} {Y : Field 2 → ℝ} {d : ℝ}

theorem continuous_orbit (hY : Continuous Y) (ω : Field 2) :
    Continuous (fun v => Y (move v ω)) :=
  hY.comp (Thermal.Heated.Exterior.Joint.continuous_transport.comp (continuous_id.prodMk continuous_const))

/-- For an open region all windows of a cylinder keep a common margin. -/
theorem margin (hV : IsOpen V) (hY : Cylinder V Y) :
    ∃ d > (0 : ℝ), ∀ v : Point 2, ‖v‖ ≤ d → Measurable[info V] (Y ∘ move v) := by
  obtain ⟨T,P,rfl⟩ := hY
  have hf (f : Recovery.Strong.Magnetic.Window V) : ∃ d > (0 : ℝ),
      Metric.cthickening d (tsupport ⇑f.val) ⊆ V :=
    f.property.1.isCompact.exists_cthickening_subset_open hV f.property.2
  choose δ hδ hs using hf
  have hm : ∃ d > (0 : ℝ), ∀ f ∈ T, d ≤ δ f := by
    by_cases hT : T.Nonempty
    · obtain ⟨g,_,hg'⟩ := T.exists_min_image δ hT
      exact ⟨δ g,hδ g,hg'⟩
    · exact ⟨1,one_pos,fun f hf => (hT ⟨f,hf⟩).elim⟩
  obtain ⟨d,hd,hm⟩ := hm
  refine ⟨d,hd,fun v hv => ?_⟩
  let _ : MeasurableSpace (Field 2) := info V
  refine P.continuous.measurable.comp (Measurable.of_eval fun f => ?_)
  refine evaluate (f := SchwartzMap.compSubConstCLM ℝ v f.val.val)
    (f.val.property.1.comp_homeomorph (Homeomorph.subRight v)) fun y hy => ?_
  have h := tsupport_comp_subset_preimage ⇑f.val.val
    (continuous_id.sub (continuous_const (y := v))) hy
  have h' : y - v ∈ tsupport ⇑f.val.val := h
  refine hs f.val (Metric.mem_cthickening_of_dist_le y (y-v) (δ f.val) _ h' ?_)
  rw [dist_eq_norm,sub_sub_cancel]
  exact hv.trans (hm f.val f.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window
end
