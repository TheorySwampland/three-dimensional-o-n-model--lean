module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Bound

/-! Transfer one experimental bound to all stationary choices of
the spectral basis, before fixing an index on the real arc. -/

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

variable {I : Type} {l' : Filter I} {q' : I → Letters A}
    {a : Parameters}

namespace Parameters

set_option maxRecDepth 4096 in
theorem growth (hm : 1 ≤ m) (h : ∀ᶠ i in l', a.Realizes ν β K t s (q' i)) :
    ∃ C > (0:ℝ), ∀ᶠ i in l', ∀ y : Base β K (q' i), Coordinate.GrowthBound y (a.d/4) C := by
  have ho := a.order
  obtain ⟨C,hC,hh⟩ := Coordinate.growth_bounds (β := β) (L := K) (t := t)
    (s := s) (a₀ := a.start) (a₁ := a.bound) (τ := a.seed.tariff A m)
    (e := a.seed.rate) (E := a.seed.cost) (Q := a.H)
    hm (by omega : 0 < a.M) a.rate a.cost a.volume a.depth
  exact ⟨C,hC,h.mono fun _ hi => hh (hi.tests hm)⟩

end Parameters

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
