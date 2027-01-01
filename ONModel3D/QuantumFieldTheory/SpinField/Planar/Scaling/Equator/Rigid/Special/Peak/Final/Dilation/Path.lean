module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Dilation.Velocity
import Mathlib.Tactic.Positivity

/-! Dependence of the optical paths on time and on the
spatial phase. The time derivative is read from the common
Fréchet derivative in the first component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Dilation

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile.Insertion (kernel kernel_smooth)
open Equator.Quiet.Profile (gain)
open Equator.Quiet.Profile.Transport.Ward (dilation dilation_value dilation_weight
  scalar variation variation_eq)
variable {L G : Point 2 → ℝ} {c y : Point 2} {h r : ℝ}

theorem path_of_derivative {L A : ℝ → Point 2 → ℝ} (h : ContDiff ℝ 1 (Function.uncurry L))
    (hd : ∀ t y, HasDerivAt (fun r => L r y) (A t y) t) : Length.Path L A := by
  refine ⟨h.continuous,?_,hd⟩
  have hh := (h.continuous_fderiv (by simp)).clm_apply (continuous_const (y := ((1:ℝ),(0:Point 2))))
  refine hh.congr fun p => ?_
  have hc := (h.differentiable (by simp) p).hasFDerivAt
  have hh' := hc.comp_hasDerivAt_of_eq p.1 ((hasDerivAt_id' p.1).prodMk
    (hasDerivAt_const p.1 p.2)) (by rfl)
  exact hh'.unique (hd p.1 p.2)

theorem optical (hs : 0 ≤ s) (c : Point 2) :
    Length.Path (fun t => Single.length t s c) (fun t => slope c (Single.length t s c)) := by
  refine path_of_derivative ?_ (fun t => length_deriv t hs c)
  have hq : ContDiff ℝ 1 (fun p : ℝ × Point 2 => Q s (exp (-p.1) • (p.2+c))) :=
    contDiff_const.mul (((Equator.Quiet.Sphere.smooth_radius.of_le
      (by simp)).div_const _).comp (contDiff_fst.neg.exp.smul (contDiff_snd.add contDiff_const)))
  exact contDiff_fst.add ((contDiff_const.add hq).log (fun _ => (D_pos hs _).ne'))

theorem test (h : ℝ) (c : Point 2) :
    Length.Path (fun t => Pole.sensor h t c) (fun t => speed c (Pole.sensor h t c)) := by
  refine path_of_derivative ?_ (fun t => sensor_deriv h t c)
  exact ((kernel_smooth h).of_le (by simp)).comp
    (contDiff_fst.neg.exp.smul (contDiff_snd.add contDiff_const))

theorem slope_add (hl : Differentiable ℝ L) (hg : Differentiable ℝ G)
    (c : Point 2) (r : ℝ) :
    slope c (L+r • G) = slope c L + r • speed c G := by
  funext y
  simp only [slope,speed,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    fderiv_add (hl y) ((hg y).const_smul r),fderiv_const_smul (hg y),
    _root_.smul_apply,_root_.add_apply]
  ring

end Dilation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
