module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Place
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the two distances to poles to control the exact change of
length throughout one terminal pattern. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas (change)
variable {z w : Atlas.Space} {q : Sphere} {x y : Point 2} {r : ℝ}


def stretch (z w : Atlas.Space) (x : Point 2) :=
  Real.sqrt (Atlas.unit x) / Real.sqrt (Atlas.unit (change z w x))

theorem stretch_pos (z w : Atlas.Space) (x : Point 2) : 0 < stretch z w x :=
  div_pos (Real.sqrt_pos.mpr (Atlas.unit_pos _)) (Real.sqrt_pos.mpr (Atlas.unit_pos _))

theorem stretch_sq (z w : Atlas.Space) (x : Point 2) : stretch z w x ^ 2 = (scale z w x).val := by
  rw [stretch,div_pow,Real.sq_sqrt (Atlas.unit_pos _).le,Real.sq_sqrt (Atlas.unit_pos _).le]
  rfl

theorem stretch_length (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hx : x ∈ Atlas.openDomain z w) (hy : y ∈ Atlas.openDomain z w) :
    radius (change z w x - change z w y) = stretch z w x * stretch z w y * radius (x-y) := by
  have he := Atlas.chart_dist z x y
  rw [← Atlas.chart_change hz hw hx,← Atlas.chart_change hz hw hy,Atlas.chart_dist,
    Real.sqrt_mul (Atlas.unit_pos _).le,Real.sqrt_mul (Atlas.unit_pos _).le] at he
  have hu := Real.sqrt_pos.mpr (Atlas.unit_pos (change z w x))
  have hv := Real.sqrt_pos.mpr (Atlas.unit_pos (change z w y))
  rw [stretch,stretch]
  field_simp
  linarith only [he]

def Edge (z w : Atlas.Space) (q : Sphere) : Prop :=
  32 * (Atlas.unit q.1 * q.2.val) ≤ dist (Atlas.chart z q.1) (-z) ∧
    32 * (Atlas.unit q.1 * q.2.val) ≤ dist (Atlas.chart z q.1) (-w)

def Close (q : Sphere) (x : Point 2) := radius (x-q.1) ≤ 4*q.2.val

theorem Close.center (q : Sphere) : Close q q.1 := by
  rw [Close,sub_self,Mobius.Table.radius_zero]
  exact mul_nonneg (by norm_num) q.2.property.le

theorem Edge.dist_le (he : Edge z w q) (hz : ‖z‖ = 1) (hx : Close q x) :
    dist (Atlas.chart z x) (Atlas.chart z q.1) ≤ 8 * (Atlas.unit q.1 * q.2.val) := by
  have hp := mul_pos (Atlas.unit_pos q.1) q.2.property
  have ht := he.1
  rw [Graph.chart_pole hz] at ht
  have hh := mul_le_mul_of_nonneg_left hx (Atlas.unit_pos q.1).le
  rw [mul_left_comm] at hh
  exact (Graph.nearby hz (by positivity) (by linarith only [ht,hp]) hh).trans_eq (by ring)

theorem Edge.domain (he : Edge z w q) (hz : ‖z‖ = 1) (hx : Close q x) :
    x ∈ Atlas.openDomain z w := by
  intro e
  have hh := he.dist_le hz hx
  rw [e,dist_comm] at hh
  linarith only [hh,he.2,mul_pos (Atlas.unit_pos q.1) q.2.property]

theorem Edge.pole (he : Edge z w q) (hz : ‖z‖ = 1) (hx : Close q x)
    {u : Atlas.Space} (h : 32 * (Atlas.unit q.1 * q.2.val) ≤ dist (Atlas.chart z q.1) (-u)) :
    3 * dist (Atlas.chart z q.1) (-u) ≤ 4 * dist (Atlas.chart z x) (-u) ∧
      4 * dist (Atlas.chart z x) (-u) ≤ 5 * dist (Atlas.chart z q.1) (-u) := by
  have h₁ := dist_triangle (Atlas.chart z q.1) (Atlas.chart z x) (-u)
  rw [dist_comm (Atlas.chart z q.1) (Atlas.chart z x)] at h₁
  have h₂ := dist_triangle (Atlas.chart z x) (Atlas.chart z q.1) (-u)
  constructor <;> linarith only [he.dist_le hz hx,h,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! Bound distortion relative to the center, both for the
separation of two points and for the radius of one point. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open QFTInfra.Foundation (radius)
open Atlas (change)
variable {z w : Atlas.Space} {q : Sphere} {x y : Point 2} {r : ℝ}


theorem fraction {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (ha : 0 ≤ a) (_hc : 0 ≤ c) (h₁ : 2*a ≤ 3*c) (h₂ : 3*d ≤ 4*b) :
    a/b ≤ 2*(c/d) := by
  rw [← mul_div_assoc,div_le_div_iff₀ hb hd]
  linarith only [mul_le_mul_of_nonneg_right h₁ hb.le,
    mul_le_mul_of_nonneg_left h₂ ha]

variable (he : Edge z w q) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
include he hz hw

theorem Edge.stretch_le (hx : Close q x) :
    stretch z w q.1 ≤ 2*stretch z w x ∧ stretch z w x ≤ 2*stretch z w q.1 := by
  have hu := he.pole hz hx he.1
  have hv := he.pole hz hx he.2
  rw [Graph.chart_pole hz,Graph.chart_pole hz] at hu
  rw [← Atlas.chart_change hz hw (he.domain hz (.center q)),
    ← Atlas.chart_change hz hw (he.domain hz hx),Graph.chart_pole hw,Graph.chart_pole hw] at hv
  have hq := Real.sqrt_pos.mpr (Atlas.unit_pos q.1)
  have hx' := Real.sqrt_pos.mpr (Atlas.unit_pos x)
  have hq' := Real.sqrt_pos.mpr (Atlas.unit_pos (change z w q.1))
  have hx'' := Real.sqrt_pos.mpr (Atlas.unit_pos (change z w x))
  constructor
  · exact fraction hq' hx'' hq.le hx'.le (by linarith only [hu.1,hq]) (by linarith only [hv.2,hq'])
  exact fraction hx'' hq' hx'.le hq.le (by linarith only [hu.2,hq]) (by linarith only [hv.1,hq'])

theorem Edge.distance (hx : Close q x) :
    (scale z w q.1).val * radius (x-q.1) ≤ 2 * radius (change z w x-change z w q.1) ∧
    radius (change z w x-change z w q.1) ≤ 2 * ((scale z w q.1).val * radius (x-q.1)) := by
  rw [stretch_length hz hw (he.domain hz hx) (he.domain hz (.center q)),← stretch_sq,pow_two]
  have hh := he.stretch_le hz hw hx
  have hp := (stretch_pos z w q.1).le
  have hr : 0 ≤ radius (x-q.1) := Real.sqrt_nonneg _
  constructor
  · rw [← mul_assoc 2,← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.1 hp) hr
  rw [← mul_assoc 2,← mul_assoc 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh.2 hp) hr

theorem Edge.unit (hx : Close q x) :
    (scale z w q.1).val ≤ 4*(scale z w x).val ∧ (scale z w x).val ≤ 4*(scale z w q.1).val := by
  have hh := he.stretch_le hz hw hx
  rw [← stretch_sq,← stretch_sq]
  constructor
  · simpa only [mul_pow,show (2:ℝ)^2=4 by norm_num] using
      pow_le_pow_left₀ (stretch_pos z w q.1).le hh.1 2
  simpa only [mul_pow,show (2:ℝ)^2=4 by norm_num] using
    pow_le_pow_left₀ (stretch_pos z w x).le hh.2 2

theorem Edge.pair (hx : Close q x) (hy : Close q y) :
    (scale z w q.1).val * radius (x-y) ≤ 4 * radius (change z w x-change z w y) := by
  rw [stretch_length hz hw (he.domain hz hx) (he.domain hz hy),← stretch_sq,pow_two,← mul_assoc 4]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have hu := mul_le_mul (he.stretch_le hz hw hx).1 (he.stretch_le hz hw hy).1
    (stretch_pos z w q.1).le (mul_pos two_pos (stretch_pos z w x)).le
  rwa [mul_mul_mul_comm,show (2:ℝ)*2=4 by norm_num] at hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
