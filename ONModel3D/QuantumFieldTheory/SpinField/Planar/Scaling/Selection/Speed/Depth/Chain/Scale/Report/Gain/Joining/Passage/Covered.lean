module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Result

/-! Transfer the screened histories to the exact stationary marginal
using the same word limit as in the open annulus estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open History (Stage)
open Carrier.Balance (Book)
open Carrier.Tier (Slim Respects)
open Joining.Projection (Certified Bounds forcing)
open Joining.Transport (rate target allowance)
open Real (log)
open scoped Classical Topology

open Joining.Projection (common)
open Spectrum (Base)
open StatisticalMechanics NonGaussian
open Carrier.Contact (Words)

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m j j₀ L₀ M N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {q : Letters A} {p : Letters (Word A m)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ι : Type} {l : Filter ι}
    {κ₀ κ δ d E P H : ℝ} {z : Calibration.Series β hc N H} {f : Experiment.Family ι A ν m}
    {c : Seed.Controls}

variable {a : Parameters}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem Parameters.Realizes.covered (h : a.Realizes ν β K t s q)
    (hm : 1 ≤ m) (hr : Cover.Canonical A r J s) :
    covers r q a.d (Cover.price a.depth a.d a.E) := by
  obtain ⟨y,ι,l,hl,f,N,hN,z,p,H,_,_,hs,hv⟩ := h
  have hB : (1:ℝ) < width m := by exact_mod_cast (show 1 < width m by unfold width; omega)
  have ho := a.order
  have hV : Precision.Volume H.process.strict y.strict (width m) (a.M+1) := ⟨a.P,a.volume,hv⟩
  exact Cover.actual H hm (by omega) hr y.strict (Experiment.words (hV.boxes hB) hB (by omega)) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
