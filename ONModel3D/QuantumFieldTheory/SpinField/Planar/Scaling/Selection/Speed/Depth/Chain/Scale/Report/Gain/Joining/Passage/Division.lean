module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar.Divide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Source

/-! On each good real parameter the finite observation is made on
the same magnetic law and with its own fixed reader. -/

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

open Letter.Packet.Field.Annulus (within beyond band)
open Critical ProbabilityTheory
open scoped NNReal ENNReal

theorem field_moments {μ : FieldLaw 2} {F : Reference.Source} (h : Reference.Generates F μ) :
    Division.Moments μ := by
  intro f _
  simpa using memLp_of_mem_interior_integrableExpSet (h.interior_zero f) (2:ℝ≥0)

variable {μ : FieldLaw 2} {Δ u τ ξ : ℝ} {W W₀ : Reader A}

theorem Parameters.Realizes.divides (h : a.Realizes ν β K t s q)
    (hb : Packet.Restart.Bundle μ Δ K q β W₀ W ξ u κ τ)
    (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    Division.Divides μ q (fun n => Noise.fine Δ n W) (within 0 R) (beyond 0 R) (band 0 R)
      (Joining.Collar.inner R) (Joining.Collar.outer R) (Joining.Collar.annulus R) := by
  obtain ⟨_,_,hr⟩ := h.collar hm
  have ht := hb.fixed.actual
  exact Joining.Collar.divides hb.conformal (ht.inside.tight ht.narrow.le)
    hb.base.strict ht.draw (half_pos a.rate) hr hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage
end
