module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Matching
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Absorb

/-! The lifted denominator is formed from the actual outer reading
and pairing. Away from the reference table it need not coincide
with a separately supplied sequence of ladder coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

variable {E V U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : ℕ → E →L[ℝ] E} {T : Line E →L[ℝ] Line E}
    {F : V →L[ℝ] E} {C : V →L[ℝ] V} {r : E →L[ℝ] V}

def system (T : Line E →L[ℝ] Line E) (F : V →L[ℝ] E)
    (C : V →L[ℝ] V) (r : E →L[ℝ] V) : Line V →L[ℝ] Line V :=
  Line.move 0 C - (Line.move 0 r).comp (T.comp (Line.move 0 F))

def stream (T : Line E →L[ℝ] Line E) (F : V →L[ℝ] E)
    (C : V →L[ℝ] V) (r : E →L[ℝ] V) : E →L[ℝ] Line V :=
  ((system T F C r)⁻¹ʳ).comp ((Line.move 0 r).comp (T.comp Line.atom))

def feedback (T : Line E →L[ℝ] Line E) (F : V →L[ℝ] E)
    (C : V →L[ℝ] V) (r : E →L[ℝ] V) : Line E →L[ℝ] Line E :=
  1 + T + T.comp ((Line.move 0 F).comp
    (((system T F C r)⁻¹ʳ).comp ((Line.move 0 r).comp T)))

theorem stream_eq (hu : IsUnit (system T F C r)) (x : E) :
    system T F C r (stream T F C r x) = Line.move 0 r (T (Line.atom x)) :=
  congrArg (fun L : Line V →L[ℝ] Line V => L (Line.move 0 r (T (Line.atom x))))
    (Ring.mul_inverse_cancel _ hu)

theorem feedback_eq (T : Line E →L[ℝ] Line E) (F : V →L[ℝ] E)
    (C : V →L[ℝ] V) (r : E →L[ℝ] V) (x : E) :
    feedback T F C r (Line.atom x) = whole T F x (stream T F C r x) := rfl

theorem stream_before (ht : Causal T A) (hu : IsUnit (system T F C r))
    (x : E) {j : ℤ} (hj : j ≤ 0) : system T F C r (stream T F C r x) j = 0 := by
  rw [stream_eq hu,Line.move_apply,sub_zero,ht.before x hj,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
