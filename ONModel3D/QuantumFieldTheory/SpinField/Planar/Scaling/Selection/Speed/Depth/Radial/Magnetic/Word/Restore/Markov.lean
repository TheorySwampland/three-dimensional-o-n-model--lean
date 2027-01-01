module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Restart.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Division
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Center

/-! Recover the exact field Markov property for any center and positive radius from a signed stationary reader on the same experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Reference MeasureTheory Filter
open Chain.Scale.Report.Gain
open Joining.Passage (Parameters)
open Joining.Noise (fine)
open Joining.Division (Restores Moments)
open Joining.Packet.Signed.Restart (Bundle)
open Joining.History (Stage)
open Carrier.Tier (Route)
open Carrier.Balance (Book Track)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {A Y : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {m : ℕ} {K : Channel (width m) A} {r : Route A (Word A m)} {J : Word A m → Law Y}
    {b : Y → A} {G : Book (Word A m) Y} {s : List (Stage (Word A m × Y))}
    {t : Track A r J b G} {o : Parameters} {β : Group3 →* Equiv.Perm A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {U W : Reader A} {q : Letters A}
    {μ : FieldLaw 2} {Δ a u κ τ : ℝ}

theorem markov (hm : 1 ≤ m) (h : o.Realizes ν β K t s q)
    (hb : Bundle μ Δ K q β U W a u κ τ)
    (hr : Restores μ (fun n => fine Δ n W)) (hM : Moments μ) : Product.Markov μ := by
  obtain ⟨_,_,hc⟩ := h.collar hm
  have hw := hb.fixed.actual
  intro x R hR
  have hd := Joining.Collar.divides hb.conformal (hw.inside.tight hw.narrow.le)
    hb.base.strict hw.draw (half_pos o.rate) hc hR
  exact Joining.Division.recenter hb.conformal (hd.conditional hr hM) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
