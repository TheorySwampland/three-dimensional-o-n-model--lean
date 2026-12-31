module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rates

/-! Use one calibrated family for the initial energy estimate, all annular
inspections, and the comparison against the stationary law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Filter Finset MeasureTheory Reference Carrier

open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open History (Stage)
open Carrier.Balance (Book)
open Carrier.Tier (Slim Respects)

open scoped Classical Topology

open Spectrum (Base)
open StatisticalMechanics NonGaussian

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m j j₀ L₀ M N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {q : Letters A} {p : Letters (Word A m)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ι : Type} {l : Filter ι}
    {f : Family ι A ν m} {κ δ : ℝ}

open Growth.Private (Budget frame)
open Joining.Projection (costAt)
open Real (exp)

variable {a : Rates} {y : Base β K q} {z : Calibration.Series β y.interior N a.H}

def Seeded (f : Family ι A ν m) (l : Filter ι) (t : Balance.Track A r J b G)
    (c : Seed.Controls) : Prop :=
  ∃ g : ∀ u, (f.volume t u).Readings,
    Seed.Source l (fun u => (f.volume t u).seed (g u)) c ∧
    ∃ p, Homogeneous p ∧ Seed.Arrives l (fun u => ((f.volume t u).seed (g u)).law) p

structure Inputs (a : Rates) (f : Family ι A ν m) (l : Filter ι)
    (t : Balance.Track A r J b G) (s : List (Stage (Word A m × U)))
    (y : Base β K q) (z : Calibration.Series β y.interior N a.H) : Prop where
  expands : f.Expands l
  turns : f.Turns l β
  calibrated : f.Calibrated l z
  seed : Seeded f l t a.seed
  screens : Screens f l t s a.depth a.d a.E
  comparison : ∃ X : Type, Precision.Actual X l (f.trial t) y.strict a.L (a.M+1) a.η a.C a.F

theorem Inputs.launch [l.NeBot] (h : Inputs a f l t s y z) (j₀ j : ℕ)
    (hκ : 0 < κ) (hf : ∀ w x, κ ≤ (r.kernel w).mass x / 2)
    (hb : Budget t s K y.interior δ a.d a.E) :
    ∃ p, ∃ h : Supply l f t z s j₀ j a.depth
      (Seed.Floor.constant A m a.seed.κ) κ δ a.d a.E p,
      Seed.Origin a.seed p ∧ Precision.VolumeAt h.process.strict y.strict (width m) (a.M+1) a.price := by
  obtain ⟨g,hs,p,hh,ha⟩ := h.seed
  have ho := hs.initial ha
  obtain ⟨_,hp,_⟩ := ho
  let w : Supply l f t z s j₀ j a.depth (Seed.Floor.constant A m a.seed.κ) κ δ a.d a.E p :=
    ⟨g,ha,hh,Seed.Floor.constant_pos a.seed.floor m,hp,y.respects,hκ,hf,hb,h.expands,h.turns,
      h.calibrated,first _ hb.disclosure a.large h.screens.first h.screens.last,
      h.screens.guards _ hb.disclosure a.large,h.screens.intervals⟩
  obtain ⟨X,hX⟩ := h.comparison
  have hw : 0 < (width m : ℝ) :=
    Nat.cast_pos.mpr (Stress.Fixed.Construction.Mesh.Root.Block.width_pos _)
  exact ⟨p,w,hs.initial ha,(hX.retained w.evolution.path a.size a.small a.cap).volume
    hw a.small a.capacity⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
