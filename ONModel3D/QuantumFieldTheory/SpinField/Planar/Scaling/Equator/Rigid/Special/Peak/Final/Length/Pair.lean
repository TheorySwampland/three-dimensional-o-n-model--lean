module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Length.Definition
import Mathlib.Tactic.Ring

/-! The two possible orders of differentiating a moving
magnetic source have the same pointwise cross term. -/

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

def second (F : Frame) (f ω a b g : Point 2 → ℝ) (y : Point 2) :=
  (-(Source.Insertion.drift F.ν (F.t+ω y) * a y) * f y +
    -codim F.ν (F.t+ω y) * driveTest F f ω a y) * b y +
  drive F f ω y * g y

theorem swap (F : Frame) (f ω a b g : Point 2 → ℝ) :
    second F f ω a b g = second F f ω b a g := by
  funext y
  simp only [second,driveTest,Pi.mul_apply,drive]
  ring

theorem Path.mixed (h : Path L D) (k : Path B U) (hν : IsFreeBoundaryState betaChi F.ν)
    (hW : Continuous W) (hK : HasCompactSupport W) :
    Curve (fun u => driveTest F (F.source W (L u)) (L u) (B u))
      (fun u => second F (F.source W (L u)) (L u) (D u) (B u) (U u)) := by
  have hi := h.curve hν hW hK
  have hc : Continuous (fun p : ℝ × Point 2 => codim F.ν (F.t+L p.1 p.2)) :=
    (continuous_codim hν).comp (continuous_const.add h.value)
  have hd : Continuous (fun p : ℝ × Point 2 => Source.Insertion.drift F.ν (F.t+L p.1 p.2)) :=
    (continuous_drift hν).comp (continuous_const.add h.value)
  have hb := hc.neg.mul hi.value
  refine ⟨hb.mul k.value,((((hd.mul h.slope).neg.mul hi.value).add
    (hc.neg.mul hi.slope)).mul k.value).add (hb.mul k.slope),?_,tsupport W,hK,?_⟩
  · intro t y
    have ha := ((codim_hasDerivAt hν _).comp t ((h.has t y).const_add F.t)).neg
    exact (ha.mul (hi.has t y)).mul (k.has t y)
  intro t y hy
  simp only [second,driveTest,drive,Frame.source,Pi.mul_apply,image_eq_zero_of_notMem_tsupport hy,
    zero_mul,mul_zero,add_zero,and_self]

end Length

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
