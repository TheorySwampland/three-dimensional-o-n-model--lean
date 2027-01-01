module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.FieldState
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Socket

/-! At the actual field, a single real stamp works for every
remote word and every depth. The identity is only used at the base. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Critical Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Calibration.High.Interpret (Stamp Realizes)
open Network.Flow.Joint.Change (exterior)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short.Free (Fields)
open Equator.Rigid (normalizedKernel)
open scoped Classical Topology Ring

namespace Bare.Rooted

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η : Wide}
    (X : Supply κ Q Δ p d u η) {m r : ℕ}
    {v : Letter.Packet.Field.Model Q Δ m A} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (W : Fields a α) {b : Mark.Book κ}

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1150000
set_option maxRecDepth 4096


open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Initial.Window (shrink)
open Network.Flow.Slot (Mass pairing)

def BaseTest : Prop :=
  ∀ (μ : Wide) (hμ : μ.val ≤ 1/10),
    let Z := X.atWidth μ hμ
    ∀ O : Flow.Family, Mark.Book.Remote Z.F O → ∀ (n : ℕ) (z : Mass Z.F u),
      pairing Z.h.fit.one Z.h.upper μ O Z.o Z.base (shrink Z.h n z) =
      pairing Z.h.fit.one Z.h.upper μ O Z.o Z.base (Z.m.lift n z)

include W in
theorem field_socket (he : X.F.ends = b.ends) : BaseTest X := by
  intro μ hμ Z O hO n z
  have h := Z.socket.self_of_nhds (fieldStamp Z W he) O hO n z
  rw [Z.arc_base] at h
  exact h

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
