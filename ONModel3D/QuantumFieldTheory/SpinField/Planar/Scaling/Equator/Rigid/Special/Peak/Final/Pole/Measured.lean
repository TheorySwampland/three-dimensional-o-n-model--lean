module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Factor

/-! Measurability of the phase-averaged magnetic
derivative on the real line. Only the positive curvature
branch will require continuity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Pole

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile.Insertion (kernel_smooth)
open Equator.Quiet.Profile (gain)
open Source.Lattice (joint_field joint_mean)
open Construction.Response.Cell (cube compact_cube)

theorem measurable_reading (hν : IsFreeBoundaryState betaChi F.ν) (w : Window) (h t : ℝ) :
    Measurable (fun p : ℝ × Point 2 => reading F w h t p.1 (exp (-F.t) • p.2)) := by
  let c (p : ℝ × Point 2) := exp (-F.t) • p.2
  let L (p : ℝ × Point 2) := Single.length t p.1 (c p)
  let f (p : ℝ × Point 2) := Single.field F w t p.1 (c p)
  have hc : Measurable c := measurable_snd.const_smul (exp (-F.t))
  have hs : Measurable (fun q : (ℝ × Point 2) × Point 2 => q.2 + c q.1) :=
    measurable_snd.add (hc.comp measurable_fst)
  have hL : Measurable (Function.uncurry L) := by
    change Measurable (fun q : (ℝ × Point 2) × Point 2 => Single.length t q.1.1 (c q.1) q.2)
    simp only [Single.length,c,D,Q,quadratic_dot,dotProduct]
    fun_prop
  have hg : Continuous (fun r => gain F.ν F.t (exp r)) :=
    continuous_iff_continuousAt.mpr fun r => (gain_hasDerivAt_exp hν _ r).continuousAt
  have hf : Measurable (Function.uncurry f) :=
    ((cut_smooth w.f).continuous.measurable.comp hs).mul (hg.measurable.comp hL)
  have hb : Measurable (Function.uncurry (fun p => sensor h t (c p))) :=
    (kernel_smooth h).continuous.measurable.comp (hs.const_smul (exp (-t)))
  have hd : Measurable (Function.uncurry
      (fun p => driveTest F (f p) (L p) (sensor h t (c p)))) :=
    (((continuous_codim hν).measurable.comp (hL.const_add F.t)).neg.mul hf).mul hb
  exact (joint_mean F hf (Y := fun p => F.field (driveTest F (f p) (L p)
    (sensor h t (c p)))) (joint_field F hd)).neg

theorem measurable_H (hν : IsFreeBoundaryState betaChi F.ν) (_hρ : 0 < F.ρ)
    (_hw : 0 < w.f) (h t : ℝ) : Measurable (H F w h t) :=
  ((measurable_reading hν w h t).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict cube)).measurable

end Pole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
