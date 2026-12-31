module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Certified
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Screen

/-! Only the finite realization itself varies with the stationary
parameter. Keep the order and all the costs outside that choice. -/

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



structure Parameters where
  seed : Seed.Controls
  M : ℕ
  j₀ : ℕ
  j : ℕ
  depth : ℕ
  κ₀ : ℝ
  κ : ℝ
  δ : ℝ
  d : ℝ
  E : ℝ
  P : ℝ
  H : ℝ
  order : 1025 ≤ M
  initial : 0 < κ₀
  floor : 0 < κ
  price : 0 < δ
  rate : 0 < d
  cost : 0 < E
  volume : 0 < P
  rows : 0 ≤ H

namespace Parameters

variable (a : Parameters)

def start := common a.j₀ a.depth a.initial a.price a.rate a.cost

def bound := common a.j a.depth a.floor a.price a.rate a.cost

def Supplied (ν : ProbabilityMeasure (SpinConfiguration 2))
    (t : Carrier.Balance.Track A r J b G) (s : List (Stage (Word A m × U)))
    (y : Base β K q) : Prop :=
  ∃ (ι : Type) (l : Filter ι) (_ : l.NeBot) (f : Experiment.Family ι A ν m),
  ∃ N ≥ a.M, ∃ (z : Calibration.Series β y.interior N a.H) (p : Letters (Word A m)),
  ∃ h : Experiment.Supply l f t z s a.j₀ a.j a.depth a.κ₀ a.κ a.δ a.d a.E p,
    Seed.Origin a.seed p ∧ Wide f l t a.depth a.d a.E ∧
    (∀ i, Cover.Screen l (fun x => Growth.Private.frame t i (f.trial t x) (f.record t x))
      s a.depth a.d a.E) ∧
    Precision.VolumeAt h.process.strict y.strict (width m) (a.M+1) a.P

variable {a} {y : Base β K q}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem Supplied.tests (h : a.Supplied ν t s y) (hm : 1 ≤ m) :
    Tested β K a.start a.bound t s (a.seed.tariff A m) a.M a.depth a.seed.rate a.seed.cost
      a.d a.E a.P a.H q := by
  obtain ⟨ι,l,hl,f,N,hN,z,p,H,hp,_,_,hv⟩ := h
  have ho := a.order
  exact trial_tested H hm (by omega) hN hp y a.volume hv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem Supplied.collar (h : a.Supplied ν t s y) (hm : 1 ≤ m) :
    ∃ C > (0:ℝ), Collar q a.depth (a.d/2) C := by
  obtain ⟨ι,l,hl,f,N,_,z,p,H,_,hw,_,hv⟩ := h
  have hB : (1:ℝ) < width m := by exact_mod_cast (show 1 < width m by unfold width; omega)
  have ho := a.order
  have hV : Precision.Volume H.process.strict y.strict (width m) (a.M+1) := ⟨a.P,a.volume,hv⟩
  exact wide_limit H hw (Experiment.words (hV.boxes hB) hB (by omega)) y.strict

end Parameters

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
