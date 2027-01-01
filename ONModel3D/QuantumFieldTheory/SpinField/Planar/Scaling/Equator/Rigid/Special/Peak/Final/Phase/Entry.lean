module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Phase.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Phase.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Scalar.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Definition
import Mathlib.Tactic.Positivity

/-! The derivative of the full discrete sum, written with
one translated insertion at the origin. No sum-to-integral
approximation is needed before averaging the phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Phase

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Construction.Mesh
open Construction.Response.Cell (cube compact_cube cube_mass)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (siteAt site_measurable)

variable {z : Site} {x : Point 2} {L : ℝ}

open Equator.Quiet.Profile.Insertion (kernel_smooth)
open StatisticalMechanics

def entry (F : Frame) (w : Window) (h t s : ℝ) (c : Point 2) :=
  Scalar.derivative F w.u (Single.window w c) (Single.length t s c) (Pole.sensor h t c)

def line (F : Frame) (w : Window) (h t s : ℝ) (c : Point 2) (a : ℝ) :=
  let ω := Single.length t s c + a • Pole.sensor h t c
  F.one w.u 0 (F.source (Single.window w c) ω) ω

def total (F : Frame) (w : Window) (h t s : ℝ) (c : Point 2) (a : ℝ) :=
  let ω := Single.length t s c + a • Pole.sensor h t c
  Equator.Quiet.Profile.Transport.Ward.total F w.u w.L (F.source (Single.window w c) ω) ω

theorem window (hw : 0 < w.f) (c : Point 2) :
    Continuous (Single.window w c) ∧ HasCompactSupport (Single.window w c) :=
  ⟨(cut_smooth _).continuous.comp (continuous_id.add continuous_const),
    (cut_compact hw).comp_homeomorph (Homeomorph.addRight c)⟩

theorem sensor (h t : ℝ) (c : Point 2) : Continuous (Pole.sensor h t c) :=
  (kernel_smooth h).continuous.comp ((continuous_id.add (continuous_const (y := c))).const_smul (exp (-t)))

theorem length (t : ℝ) (hs : 0 ≤ s) (c : Point 2) : Continuous (Single.length t s c) := by
  have hq : Continuous (fun y : Point 2 => Q s (exp (-t) • (y+c))) :=
    continuous_const.mul ((Equator.Quiet.Sphere.smooth_radius.continuous.div_const _).comp
      ((continuous_id.add (continuous_const (y := c))).const_smul (exp (-t))))
  exact continuous_const.add ((continuous_const.add hq).log (fun _ => (D_pos hs _).ne'))

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hw : 0 < w.f) (h t : ℝ) (hs : 0 ≤ s)
include hν hρ hA hw hs

theorem line_shift (c : Point 2) (a : ℝ) :
    total F w h t s c a =
      ∑ z ∈ box (F.extent w.L), F.clip w.L z * line F w h t s (c+F.position z) a := by
  refine Finset.sum_congr rfl fun z _ => congrArg (F.clip w.L z * ·) ?_
  rw [one hν hρ hA (window hw c).1 (window hw c).2
    ((length t hs c).add ((sensor h t c).const_smul a))]
  have he (y : Point 2) : y+F.position z+c = y+(c+F.position z) := by
    rw [add_assoc,add_comm (F.position z)]
  have hW : translate F z (Single.window w c) = Single.window w (c+F.position z) := by
    funext y
    simp only [translate,Single.window,he]
  have hL : translate F z (Single.length t s c + a • Pole.sensor h t c) =
      Single.length t s (c+F.position z) + a • Pole.sensor h t (c+F.position z) := by
    funext y
    simp only [translate,Single.length,Pole.sensor,Pi.add_apply,Pi.smul_apply,he]
  rw [hW,hL]
  rfl

theorem derivative (c : Point 2) : HasDerivAt (total F w h t s c)
    (∑ z ∈ box (F.extent w.L), F.clip w.L z * entry F w h t s (c+F.position z)) 0 := by
  rw [funext (line_shift hν hρ hA hw h t hs c)]
  refine HasDerivAt.fun_sum fun z _ => HasDerivAt.const_mul _ ?_
  exact one_derivative hν hρ hA (window hw _).1 (window hw _).2
    (length t hs _) (sensor h t _) w.u 0

end Phase

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
