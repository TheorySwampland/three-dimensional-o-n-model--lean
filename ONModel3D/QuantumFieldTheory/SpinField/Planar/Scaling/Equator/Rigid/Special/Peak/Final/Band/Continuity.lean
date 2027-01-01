module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Growth
import Mathlib.Tactic.Positivity

/-! Continuity on the entire rescaled integration domain,
including both radial cutoffs and the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Band

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_zero)
open Source.Lattice (Window)
open Source.Insertion (point_bounded point_le drive driveTest)
open Continuity (Bounded Supported)

variable {F : Frame} {w : Window} {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [FirstCountableTopology A]

namespace Chart

variable (p : Chart)

theorem continuous_Q : Continuous (fun y => Q p.s (p.x y)) :=
  continuous_const.mul ((Equator.Quiet.Sphere.smooth_radius.continuous.div_const _).comp
    p.continuous_x)

theorem continuous_J : Continuous (fun y => J p.s (p.x y) p.u) :=
  (continuous_const.add p.continuous_Q).div
    (continuous_const.add (continuous_const.mul p.continuous_Q))
    fun y => (zero_lt_one.trans_le (p.factor y)).ne'

theorem continuous_position : Continuous p.position := by
  have hu : Continuous (fun y => U p.s (p.x y) p.u) :=
    (continuous_const.add p.continuous_Q).div
      (continuous_const.add (continuous_const.mul p.continuous_Q))
      fun y => (zero_lt_one.trans_le (p.vertical y)).ne'
  exact (continuous_const.mul hu).smul (p.continuous_x.const_smul p.u)

theorem continuous_density : Continuous p.density := by
  have hc : Continuous (fun y => Source.Motion.stretch p.s (p.x y) p.u) :=
    continuous_const.add (((continuous_const.mul p.continuous_Q).mul continuous_const).div
      ((continuous_const.add p.continuous_Q).mul
        (continuous_const.add (continuous_const.mul p.continuous_Q))) fun y =>
          (mul_pos (zero_lt_one.trans_le (p.base y)) (zero_lt_one.trans_le (p.factor y))).ne')
  have hv : Continuous (fun y => Source.Cap.window p.n (atPoint p.s (p.x y))) :=
    (Source.Cap.window_smooth p.n).continuous.comp (p.continuous_x.const_smul (-√p.s))
  have hj : Continuous (fun y => jacobian p.t p.s (p.x y) p.u) :=
    ((continuous_const.mul p.continuous_J).pow 3).mul hc
  exact (hv.mul (continuous_const.mul (p.continuous_J.pow 6))).div hj
    fun y => (jacobian_pos p.t p.pos.le (p.x y) p.path).ne'

theorem continuous_breadth : Continuous p.breadth := by
  have hs (y : Point 2) :
      slot (atPoint p.s (p.x y)) p.u = 1+p.u*Q p.s (p.x y) := by
    rw [slot,quadratic_atPoint p.pos.le]
  change Continuous (fun y => Source.Motion.breadth p.t p.s (p.x y) p.u)
  simp only [Source.Motion.breadth,hs,chartScale,exp_shiftTime _ p.pos.le]
  exact ((continuous_const.mul (continuous_const.add p.continuous_Q)).div_const _).div
    ((continuous_const.add (continuous_const.mul p.continuous_Q)).pow 2)
    fun y => (sq_pos_of_pos (zero_lt_one.trans_le (p.factor y))).ne'

theorem continuous_shear (h : ℝ) : Continuous (Spatial.shear p.t p.s p.u h) := by
  have hc : Continuous (fun y => atPoint p.s (p.x y)) := p.continuous_x.const_smul (-√p.s)
  have hs : Continuous (fun y => slot (atPoint p.s (p.x y)) p.u) := by
    simp only [slot,quadratic_atPoint p.pos.le]
    exact continuous_const.add (continuous_const.mul p.continuous_Q)
  exact (continuous_const.div hs (fun _ => (slot_pos _ p.path.1).ne')).smul hc

end Chart

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
