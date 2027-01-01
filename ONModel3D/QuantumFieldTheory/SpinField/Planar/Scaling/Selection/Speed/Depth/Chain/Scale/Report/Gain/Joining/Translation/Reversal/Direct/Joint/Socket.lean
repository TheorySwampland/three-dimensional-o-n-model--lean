module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Socket

/-! A measured observation in a remote exterior sees the finite high lift as a literal shrinking, retaining any fixed scalar price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint

open Finset Filter Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet Isolated anchor)
open Acceleration.Cluster (Scheme site castMap)
open Shield.Final.Frozen (Row points)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update_self update_of_ne)
open Slot (Mass)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m n : ℕ}
    {X Y : Finset Site} {D S T : Finset (Finset Site)} {i : Site}
    (η : Wide) {f : Row F u r → ℝ}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000


open Network.Eliminate (low)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Window (shrink)
open Slot (point pairing)

theorem read_socket {γ c : ℝ} (h : Slot.Room F u η γ) (o : F.Tables) (v : Table.Map F.Tone)
    (O : Flow.Family) {k : Mass F u → ℝ} (hk : Tested k)
    (he : ∀ w, k (point η w) =
      c * Flow.value F.cost F.period_pos (F.put o η.width v) η.width (Flow.join O w.val)) :
    k = fun μ => c * pairing h.fit.one h.upper η O o v μ := by
  have hh : Tested (pairing h.fit.one h.upper η O o v) := ⟨_,fun _ => rfl⟩
  exact hk.ext_point η (hh.mul c) fun w => by rw [he,Slot.pairing_point]

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η}
    (X₀ : Calibration.High.Supply κ Q Δ p d u η)

def Sockets (v : Table.Map X₀.F.Tone) : Prop :=
  ∀ O : Flow.Family, Mark.Book.Remote X₀.F O → ∀ n μ,
    pairing X₀.h.fit.one X₀.h.upper η O X₀.o v (shrink X₀.h n μ) =
      pairing X₀.h.fit.one X₀.h.upper η O X₀.o v (X₀.arc n v μ)

theorem sockets :
    ∀ᶠ v in 𝓝 X₀.base, ∀ _ : Calibration.High.Interpret.Stamp X₀.h X₀.m.a X₀.o v,
      Sockets X₀ v := X₀.socket

variable {X₀} {v : Table.Map X₀.F.Tone}

theorem Sockets.replace (hs : Sockets X₀ v) {O : Flow.Family}
    (hO : Mark.Book.Remote X₀.F O) {c : ℝ} {k : Mass X₀.F u → ℝ} (hk : Tested k)
    (he : ∀ w, k (point η w) =
      c * Flow.value X₀.F.cost X₀.F.period_pos (X₀.F.put X₀.o η.width v) η.width (Flow.join O w.val))
    (n : ℕ) (μ : Mass X₀.F u) :
    k (X₀.arc n v μ) = k (shrink X₀.h n μ) := by
  rw [read_socket η X₀.h X₀.o v O hk he]
  exact congrArg (c * ·) (hs _ hO n μ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint
end
