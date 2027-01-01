module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Source
import Mathlib.Tactic.Ring

/-! A jointly continuous logarithmic length and its time
derivative induce a common compactly supported source curve.
The logarithm itself need not vanish at infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Insertion
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Length

variable {F : Frame} {W ω a : Point 2 → ℝ} {L D B U : ℝ → Point 2 → ℝ}

open Equator.Quiet.Profile (codim gain)

structure Path (L D : ℝ → Point 2 → ℝ) : Prop where
  value : Continuous (Function.uncurry L)
  slope : Continuous (Function.uncurry D)
  has : ∀ u y, HasDerivAt (fun v => L v y) (D u y) u

theorem straight {d e : Point 2 → ℝ} (hd : Continuous d) (he : Continuous e) :
    Path (fun r => d + r • e) (fun _ => e) := by
  refine ⟨(hd.comp continuous_snd).add (continuous_fst.mul (he.comp continuous_snd)),
    he.comp continuous_snd,fun r y => ?_⟩
  simpa only [one_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using ((hasDerivAt_id' r).mul_const (e y)).const_add (d y)

theorem Path.curve (h : Path L D) (hν : IsFreeBoundaryState betaChi F.ν)
    (hW : Continuous W) (hK : HasCompactSupport W) :
    Curve (fun u => F.source W (L u))
      (fun u => driveTest F (F.source W (L u)) (L u) (D u)) := by
  have hg : Continuous (fun r => gain F.ν F.t (exp r)) :=
    continuous_iff_continuousAt.mpr fun r => (gain_hasDerivAt_exp hν _ r).continuousAt
  have hf : Continuous (fun p : ℝ × Point 2 => F.source W (L p.1) p.2) :=
    (hW.comp continuous_snd).mul (hg.comp h.value)
  have hc : Continuous (fun p : ℝ × Point 2 => codim F.ν (F.t+L p.1 p.2)) :=
    (continuous_codim hν).comp (continuous_const.add h.value)
  refine ⟨hf,(hc.neg.mul hf).mul h.slope,?_,tsupport W,hK,?_⟩
  · intro t x
    refine (((gain_hasDerivAt_exp hν F.t _).comp t (h.has t x)).const_mul
      (W x)).congr_deriv ?_
    simp only [driveTest,drive,Frame.source,Pi.mul_apply]
    ring
  intro u y hy
  simp only [driveTest,drive,Frame.source,Pi.mul_apply,image_eq_zero_of_notMem_tsupport hy,
    zero_mul,mul_zero,and_self]

end Length

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
