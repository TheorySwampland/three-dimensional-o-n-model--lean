module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Leg
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Tactic.Linarith

/-! One smooth, nonnegative, unit-mass window supplies both colors
of the exterior test. Its support is small enough for the reflected
window to avoid any prescribed bounded region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical Filter MeasureTheory Stress
open QFTInfra.Foundation (Point)
open Stress.Geometry (continuous_radius radius_smul)
open Stress.Insertion.Radial (axisTime radius_axisTime)
open Stress.Shear.Net.Window (Atom)
open scoped Topology

structure Detector (d : ℝ) where
  test : RealTest
  compact : HasCompactSupport ⇑test
  nonneg : ∀ x, 0 ≤ test x
  mass : (∫ x, test x) = 1
  away : 0 ∉ tsupport ⇑test
  small : ∀ x ∈ tsupport ⇑test, QFTInfra.Foundation.radius x < (max 1 d)⁻¹

theorem detector (d : ℝ) : Nonempty (Detector d) := by
  let r := (max 1 d)⁻¹
  have hr : 0 < r := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let u := (r/2) • axisTime
  have hu : QFTInfra.Foundation.radius u = r/2 := by
    rw [show u = (r/2) • axisTime from rfl,radius_smul (half_pos hr).le,radius_axisTime,mul_one]
  have he := (continuous_radius.tendsto u).eventually
    (Ioo_mem_nhds (show 0 < QFTInfra.Foundation.radius u by rw [hu]; exact half_pos hr)
      (show QFTInfra.Foundation.radius u < r by rw [hu]; exact half_lt_self hr))
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  let b : ContDiffBump u := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let hc := b.hasCompactSupport_normed (μ := volume)
  let f : RealTest := hc.toSchwartzMap b.contDiff_normed
  have hs : tsupport ⇑f = Metric.closedBall u δ := b.tsupport_normed_eq
  refine ⟨⟨f,hc,b.nonneg_normed,b.integral_normed,?_,fun x hx => (hb (hs ▸ hx)).2⟩⟩
  intro h₀
  have hz := (hb (show 0 ∈ Metric.closedBall u δ from hs ▸ h₀)).1
  simp [QFTInfra.Foundation.radius] at hz

variable {d : ℝ} (a : Detector d)

theorem Detector.inside (x : Point 2) (hx : x ∈ tsupport ⇑a.test) : QFTInfra.Foundation.radius x < 1 :=
  (a.small x hx).trans_le (inv_le_one_of_one_le₀ (le_max_left _ _))

def Detector.atom (i : Fin 2) : Atom :=
  ⟨⟨1,fun _ => i,fun _ => a.test⟩,fun _ => ⟨a.compact,a.away⟩,fun _ => a.inside⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
