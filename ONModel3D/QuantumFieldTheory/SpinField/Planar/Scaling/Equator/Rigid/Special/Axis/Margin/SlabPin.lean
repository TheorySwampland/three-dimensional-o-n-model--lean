module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Coordinates

/-! Pinning a spacetime point replaces its time component by zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open QFTInfra.Foundation
open NonGaussian.Harmonic.Spectrum (place place_time)

def pinTime (b : Bool) (t : ℝ) : ℝ := if b then 0 else t

def pinPoint (b : Bool) (x : Point 2) : Point 2 :=
  Reading.event.symm (pinTime b (Reading.event x).1, (Reading.event x).2)

@[simp] theorem event_pinPoint (b : Bool) (x : Point 2) :
    Reading.event (pinPoint b x) = (pinTime b (Reading.event x).1, (Reading.event x).2) :=
  Reading.event.apply_symm_apply _

@[simp] theorem pinPoint_false (x : Point 2) : pinPoint false x = x := by
  simp [pinPoint, pinTime]

theorem pinPoint_apply (b : Bool) (x : Point 2) (i : Fin 3) :
    pinPoint b x i = if b && i == 0 then 0 else x i := by
  cases i using Fin.cases with
  | zero =>
    change place (pinTime b (Reading.event x).1) (Reading.event x).2 0 = _
    rw [place_time, Reading.event_apply]
    cases b <;> rfl
  | succ i =>
    change place (pinTime b (Reading.event x).1) (Reading.event x).2 i.succ = _
    rw [Reading.place_tail, Reading.event_apply]
    simp [Boundary.tail]

theorem continuous_pinTime (b : Bool) : Continuous (pinTime b) := by
  cases b
  · exact continuous_id
  · exact continuous_const

theorem continuous_pinPoint (b : Bool) : Continuous (pinPoint b) :=
  Reading.event.symm.continuous.comp
    (((continuous_pinTime b).comp (continuous_fst.comp Reading.event.continuous)).prodMk
      (continuous_snd.comp Reading.event.continuous))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
