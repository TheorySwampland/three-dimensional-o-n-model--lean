module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The symmetric difference between a spherical hole and its Euclidean tangent ball lies in a fixed band after rescaling at the leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical.Atlas (chart north unit unit_pos unit_le pole_dist chart_dist)
open Selection.Letter.Period.Magnetic.Insertion (band band_measurable)
open Stress.Geometry (continuous_radius radius_smul)
open UniqueCFT.Rigidity.Profile (Vector)
open Filter MeasureTheory
open scoped Classical Topology

variable {x y : Vector} {t : ℝ}

def chord (x y : Vector) := dist (chart north y) (chart north x)

theorem chord_eq (x y : Vector) :
    chord x y = Real.sqrt (unit y) * Real.sqrt (unit x) * QFTInfra.Foundation.radius (y-x) := by
  rw [chord,chart_dist,Real.sqrt_mul (unit_pos _).le]

def mismatch (x : Vector) (t : ℝ) :=
  {y | t < QFTInfra.Foundation.radius (y-x) ∧ chord x y ≤ t * unit x} ∪
  {y | QFTInfra.Foundation.radius (y-x) ≤ t ∧ t * unit x < chord x y}

theorem measurable_mismatch (x : Vector) (t : ℝ) : MeasurableSet (mismatch x t) := by
  have hf : Measurable (fun y => QFTInfra.Foundation.radius (y-x)) :=
    (continuous_radius.comp (continuous_id.sub continuous_const)).measurable
  have hg : Measurable (chord x) :=
    ((Spherical.Atlas.chart_continuous _).dist continuous_const).measurable
  exact ((measurableSet_lt measurable_const hf).inter (measurableSet_le hg measurable_const)).union
    ((measurableSet_le hf measurable_const).inter (measurableSet_lt measurable_const hg))

theorem outside_iff (h : y ∉ mismatch x t) :
    t < QFTInfra.Foundation.radius (y-x) ↔ t * unit x < chord x y :=
  ⟨fun h₁ => lt_of_not_ge fun h₂ => h (Or.inl ⟨h₁,h₂⟩),
   fun h₁ => lt_of_not_ge fun h₂ => h (Or.inr ⟨h₂,h₁⟩)⟩

theorem root_le (x : Vector) : Real.sqrt (unit x) ≤ 1 :=
  (Real.sqrt_le_one.mpr (unit_le x))

theorem triangle (x y : Vector) :
    2 * Real.sqrt (unit x) ≤ chord x y + 2 * Real.sqrt (unit y) := by
  rw [← pole_dist,← pole_dist,chord,dist_comm (chart north y)]
  exact dist_triangle _ _ _

theorem inside_tangent (ht : t ≤ 1) (h : chord x y ≤ t * unit x) : QFTInfra.Foundation.radius (y-x) ≤ 2*t := by
  have hx := Real.sqrt_pos.mpr (unit_pos x)
  have hu : t * unit x ≤ Real.sqrt (unit x) := by
    have h₁ : unit x ≤ Real.sqrt (unit x) := by
      simpa only [Real.mul_self_sqrt (unit_pos x).le,mul_one] using
        mul_le_mul_of_nonneg_left (root_le x) hx.le
    exact (mul_le_of_le_one_left (unit_pos x).le ht).trans h₁
  have hh : Real.sqrt (unit x) ≤ 2 * Real.sqrt (unit y) := by
    linarith only [triangle x y,h.trans hu]
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hx.le)
    (show 0 ≤ QFTInfra.Foundation.radius (y-x) from Real.sqrt_nonneg _)
  rw [chord_eq] at h
  rw [Real.mul_self_sqrt (unit_pos x).le] at hm
  exact le_of_mul_le_mul_left (by linarith only [h,hm]) (unit_pos x)

theorem outside_tangent (ht : t ≤ 1) (hr : QFTInfra.Foundation.radius (y-x) ≤ t) (h : t * unit x < chord x y) :
    t / 2 < QFTInfra.Foundation.radius (y-x) := by
  have hx := Real.sqrt_pos.mpr (unit_pos x)
  have hu : chord x y ≤ Real.sqrt (unit x) := by
    rw [chord_eq]
    exact (mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) hx.le) (hr.trans ht)).trans
      (mul_le_of_le_one_left hx.le (root_le _))
  have hh : Real.sqrt (unit y) ≤ 2 * Real.sqrt (unit x) := by
    have hm := triangle y x
    rw [show chord y x = chord x y from dist_comm ..] at hm
    linarith only [hm,hu,hx]
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hx.le)
    (show 0 ≤ QFTInfra.Foundation.radius (y-x) from Real.sqrt_nonneg _)
  rw [chord_eq] at h
  rw [mul_assoc (2:ℝ) _ _,Real.mul_self_sqrt (unit_pos x).le] at hm
  exact lt_of_mul_lt_mul_left (by linarith only [h,hm]) (unit_pos x).le

theorem mismatch_band (ht : 0 < t) (hu : t ≤ 1) :
    mismatch x t ⊆ band x (t*(1/2)) (t*3) := by
  intro y hy
  rcases hy with ⟨hr,hd⟩|⟨hr,hd⟩
  · exact ⟨by linarith,by linarith [inside_tangent hu hd]⟩
  exact ⟨by linarith [outside_tangent hu hr hd],by linarith⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
