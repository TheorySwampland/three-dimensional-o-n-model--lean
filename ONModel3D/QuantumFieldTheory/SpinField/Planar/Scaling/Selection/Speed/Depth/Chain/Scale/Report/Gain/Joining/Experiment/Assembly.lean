module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Targets
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Inputs

/-! Assemble the data on the same finite samples. The comparisons use the
corrected trial readouts whose microscopic seed is observed at the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {κ η : ℝ} {u : ι → Sample A m}
    {D : ι → ℕ → Site → Word A m → Law A}

open History (Stage)
open Joining.Projection (costAt)
open Joining.Shield.Layer (Target)
variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {J : Word A m → Law U} {b : U → A} {G : Balance.Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Balance.Track A r J b G}
    {L₀ : ℕ} {d E : ℝ} {hν : IsFreeBoundaryState betaChi ν}
    {y : ∀ j, Profile ν r κ η (u j).depth}

open Spectrum (Base)
open History (Disclosure)
open Meet.Terminal (rule)
variable {a : Rates} {Q : Letters A} {K : Channel (width m) A}
    {x : Base β K Q} {z : Calibration.Series β x.interior N a.H}

structure RealSample (a : Rates) (u : ι → Sample A m)
    (y : ∀ j, Profile ν r κ η (u j).depth) (l : Filter ι)
    (hν : IsFreeBoundaryState betaChi ν) (t : Balance.Track A r J b G)
    (D : ι → ℕ → Site → Word A m → Law A) (s : List (Stage (Word A m × U)))
    (x : Base β K Q) (z : Calibration.Series β x.interior N a.H) : Prop where
  boxes : Profile.Boxes u y l
  symmetry : ∀ g S, ∀ᶠ j in l, (u j).Symmetry β r.kernel g S
  calibration : ∀ i w v b, Tendsto (fun j => (D j i w v).mass b) l
    (𝓝 ((rule (z.interior i) 0 v).mass b))
  seed : Seeded (Sample.family r.kernel u hν D) l t a.seed
  targets : Profile.Targets u y l hν t D s a.depth a.d a.E
  comparison : ∃ X : Type, Precision.Actual X l ((Sample.family r.kernel u hν D).trial t)
    x.strict a.L (a.M+1) a.η a.C a.F

theorem RealSample.inputs (h : RealSample a u y l hν t D s x z)
    (hr : r.kernel = rule x.interior 0) (hs : Disclosure (b ∘ Prod.snd) s) :
    Inputs a (Sample.family r.kernel u hν D) l t s x z :=
  ⟨h.boxes.expands hν D,Sample.turns hν D x.interior hr x.respects h.symmetry,
    h.calibration,h.seed,h.targets.screens h.boxes hs,h.comparison⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
