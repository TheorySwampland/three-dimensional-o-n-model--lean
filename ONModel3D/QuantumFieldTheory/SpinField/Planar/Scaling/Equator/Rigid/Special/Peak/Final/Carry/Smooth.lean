module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Carry.Generator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Pole
import Mathlib.Tactic.Positivity

/-! Simultaneous smoothness in the path parameter and the
spatial test point, including the omitted pole of the inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Carry

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (kernel kernel_smooth)
open Equator.Quiet.Sphere (smooth_radius)
open scoped ContDiff

theorem joint_direction (t : ℝ) (hh : 0 < h) (hp : h ≤ ‖atPoint s x‖) :
    ContDiff ℝ ∞ (Function.uncurry (Source.Lattice.direction t s h x)) := by
  let q := atPoint s x
  let v (p : ℝ × Point 2) := (chartScale t s x)⁻¹ • p.2
  let a (p : ℝ × Point 2) := -p.1
  have hv : ContDiff ℝ ∞ v := contDiff_snd.const_smul _
  have ha : ContDiff ℝ ∞ a := contDiff_fst.neg
  have hd : ContDiff ℝ ∞ (fun p => denominator q (v p) (a p)) := by
    simp only [denominator,quadratic_dot,dotProduct]
    fun_prop
  have hn : ContDiff ℝ ∞ (fun p => v p + (a p * Source.quadratic (v p)) • q) :=
    hv.add ((ha.mul ((smooth_radius.div_const _).comp hv)).smul contDiff_const)
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hz : denominator q (v p) (a p) = 0
  · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (Continuity.at_pole (continuous_const (y := q)) hv.continuous ha.continuous
        hh (fun _ => hp) hz)
  exact (kernel_smooth h).contDiffAt.comp p
    (((hd.contDiffAt.inv hz).smul hn.contDiffAt).sub contDiffAt_const)

theorem joint_length (t : ℝ) (hs : 0 < s) (x : Point 2) :
    ContDiff ℝ ∞ (Function.uncurry (lengthLog t s x)) := by
  have hq := Q_nonneg hs.le x
  have hu : ContDiff ℝ ∞ (fun p : ℝ × Point 2 => U s x p.1) :=
    contDiff_const.div (contDiff_const.add ((contDiff_fst.pow 2).mul contDiff_const))
      fun _ => by positivity
  have hw : ContDiff ℝ ∞ (fun p : ℝ × Point 2 =>
      (exp t * U s x p.1)⁻¹ • p.2 + p.1 • x) :=
    (((contDiff_const.mul hu).inv (fun p =>
      (mul_pos (exp_pos t) (U_pos hs.le x p.1)).ne')).smul contDiff_snd).add
      (contDiff_fst.smul contDiff_const)
  exact (contDiff_const.add (hu.log (fun p => (U_pos hs.le x p.1).ne'))).add
    ((contDiff_const.add (contDiff_const.mul ((smooth_radius.div_const _).comp hw))).log
      (fun _ => (D_pos hs.le _).ne'))

end Carry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
