module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Carry.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Length.Pair
import Mathlib.Tactic.Ring

/-! Both the logarithmic length and the transported direction
are continuous paths with continuous spatially varying velocities. -/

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

open scoped ContDiff

def transport (c : Point 2) (a : Point 2 → ℝ) (y : Point 2) :=
  -fderiv ℝ a y (speed c y)

theorem transport_joint {L : ℝ → Point 2 → ℝ} (hl : ContDiff ℝ ∞ (Function.uncurry L))
    (c : Point 2) :
    Continuous (Function.uncurry (fun u => transport c (L u))) := by
  have hp : ContDiff ℝ ∞ (Function.uncurry (fun p : ℝ × Point 2 => L p.1)) :=
    hl.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  have hv : ContDiff ℝ ∞ (fun p : ℝ × Point 2 => speed c p.2) := by
    simp only [speed,scale,sqLength,dotProduct]
    fun_prop
  exact (hp.fderiv_apply contDiff_snd hv (by simp)).continuous.neg

theorem length_path (t : ℝ) (hs : 0 < s) (hh : 0 < h) (hp : h ≤ ‖atPoint s x‖) :
    Length.Path (lengthLog t s x) (fun u => generator (b t s x) (lengthLog t s x u)) := by
  have hl := joint_length t hs x
  have hv : Continuous (fun p : ℝ × Point 2 => scale (b t s x) p.2) := by
    simp only [scale,dotProduct]
    fun_prop
  refine ⟨hl.continuous,hv.add (transport_joint hl (b t s x)),?_⟩
  intro u y
  simpa only [Source.Lattice.along,zero_smul,add_zero] using generator_deriv hs hh hp t u 0 y

theorem direction_path (t : ℝ) (hs : 0 < s) (hh : 0 < h) (hp : h ≤ ‖atPoint s x‖) :
    Length.Path (Source.Lattice.direction t s h x) (fun u => transport (b t s x) (Source.Lattice.direction t s h x u)) := by
  have hb := joint_direction t hh hp
  refine ⟨hb.continuous,transport_joint hb _,?_⟩
  intro u y
  have hz := (generator_deriv hs hh hp t u 1 y).sub ((length_path t hs hh hp).has u y)
  have hl := (length_smooth t hs.le x u).differentiable (by simp) y
  have hd := (direction_smooth t s x u hh hp).differentiable (by simp) y
  simp only [Source.Lattice.along,one_smul,Pi.add_apply,generator,fderiv_add hl hd,
    _root_.add_apply] at hz
  refine (hz.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact .of_forall fun r => by simp only [Pi.sub_apply,add_sub_cancel_left]
  unfold transport
  ring

end Carry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
