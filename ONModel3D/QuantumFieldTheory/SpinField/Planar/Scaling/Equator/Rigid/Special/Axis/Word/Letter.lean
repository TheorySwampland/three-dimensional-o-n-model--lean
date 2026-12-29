module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Chain.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Heat.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Physical
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Concentrate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Slab
import Mathlib.MeasureTheory.Group.Integral

/-! A letter consists of one spin component and one translated product
bump. The positive time and space factors both have mass one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical MeasureTheory Margin
open Critical.Rotation (Plane)
open Turn (Event)
open QFTInfra.Foundation
open scoped ContDiff

structure Letter where
  color : Fin 2
  level : ℕ
  point : Event

namespace Letter

variable (b : Letter)

def temporal (s : ℝ) := slabTime b.level (s - b.point.1)

def spatial := Trace.bump b.level b.point.2

def plane := Transfer.chartBump b.level b.point.2

theorem temporal_smooth : ContDiff ℝ ∞ b.temporal :=
  (timeBump b.level).contDiff_normed.comp (contDiff_id.sub contDiff_const)

theorem temporal_compact : HasCompactSupport b.temporal :=
  (timeBump b.level).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subRight b.point.1)

theorem temporal_nonneg (s : ℝ) : 0 ≤ b.temporal s := slabTime_nonneg _ _

theorem temporal_mass : (∫ s, b.temporal s) = 1 := by
  rw [← integral_add_right_eq_self _ b.point.1]
  simpa only [temporal,add_sub_cancel_right] using slabTime_mass b.level

theorem spatial_smooth : ContDiff ℝ ∞ b.spatial := Trace.smooth _ _

theorem spatial_compact : HasCompactSupport b.spatial := Trace.compact _ _

theorem spatial_nonneg (x : Plane) : 0 ≤ b.spatial x := spatialWindow_nonneg _ _

theorem spatial_mass : (∫ x, b.spatial x) = 1 := by
  rw [← integral_add_right_eq_self _ b.point.2]
  simpa only [spatial,Trace.bump,add_sub_cancel_right] using spatialWindow_mass b.level

theorem plane_smooth : ContDiff ℝ ∞ b.plane := Transfer.chartSmooth _ _

theorem plane_compact : HasCompactSupport b.plane := Transfer.chartCompact _ _

theorem plane_nonneg (x : Plane) : 0 ≤ b.plane x := spatialWindow_nonneg _ _

def test : RealTest :=
  Transfer.separatedTest b.temporal_smooth b.spatial_smooth b.temporal_compact b.spatial_compact

theorem test_apply (x : Point 2) :
    b.test x = b.temporal (x 0) * b.spatial (Reading.event x).2 :=
  Transfer.separatedTest_apply _ _ _ _ x

theorem test_compact : HasCompactSupport ⇑b.test :=
  Transfer.separatedTest_compact _ _ _ _

theorem test_nonneg (x : Point 2) : 0 ≤ b.test x := by
  rw [test_apply]
  exact mul_nonneg (b.temporal_nonneg _) (b.spatial_nonneg _)

theorem test_translate (x : Point 2) :
    b.test x = concentratingWindow b.level (Reading.event x - b.point) := by
  rw [test_apply]
  rfl

def entry : QFTInfra.WightmanAxiom.JointField.Letter 2 (Fin 2) :=
  (b.color,QFTInfra.WightmanAxiom.JointField.complexify b.test)

end Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
