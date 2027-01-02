module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Transpose

/-! The vacuum response is the transpose of the principal block after applying the transpose of the measured dual. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border

open Filter Finset Network Network.Flow
open Slot (Block)
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {o : F.Tables} {N : Tuning κ} {V : Flow.Family → ℝ}
    {r : ℕ} (s : F.Solvable ι N r o V)
    (W : Flow.Family → ℝ)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def tail (j : Fin r) (i : κ) :=
  ∑ h, F.ends.right i h * (F.tail N s.density rfl).form W (h,j)

def emptyField : Block (κ ⊕ Fin 1) :=
  arrange ((F.propagator s.ladder rfl (F.flat o) rfl).form W)
    ((F.hollowed o).form W) (fun _ => N.vacuum)

def principalPart (i : κ × κ) :=
  entry (.inl i.1) (.inl i.2) ((emptyField s W)⁻¹ʳ)

def replyVector (j : Fin r) :=
  back (principalPart s W) (back (s.twin.form W) (tail s W j))

theorem reply (i : Fin F.ends.count) (j : Fin r) :
    s.motor.far.form W (i,j) = ∑ k, F.ends.left k i * replyVector s W j k := by
  let K := Symbol.bordered (F.propagator s.ladder rfl (F.flat o) rfl)
    (F.hollowed o) rfl rfl s.steady (fun _ => N.vacuum) s.empty
  let y := back (s.twin.form W) (tail s W j)
  change (∑ k, F.ends.left k i * ∑ l, K.form W (.inl l,.inl k) * y l) = _
  refine sum_congr rfl fun k _ => congrArg (F.ends.left k i * ·) ?_
  refine sum_congr rfl fun l _ => congrArg (· * y l) ?_
  exact read_inverse _ _ rfl rfl s.steady _ s.empty W (.inl l) (.inl k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end
