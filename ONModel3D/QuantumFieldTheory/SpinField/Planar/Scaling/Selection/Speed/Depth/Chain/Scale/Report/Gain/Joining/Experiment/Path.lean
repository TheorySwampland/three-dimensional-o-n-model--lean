module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.First

/-! The microscopic law is sampled once. All laws of the process are then
computed by the actual calibrated channels, with a common probability floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Growth.Private (Volume)
open Joining.Shield.Frontier (Ordered)
open scoped Classical Topology

variable {B U : Type} [Fintype B] [Fintype U] {m i N : ℕ}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Layout m}

open StatisticalMechanics NonGaussian

open Growth.Private (Frame First Guarded Records Equivariant)
open Recovery.Letter.Restart.Symmetry (Group3)
variable {ι : Type} {l : Filter ι} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {β : Group3 →* Equiv.Perm B}

open History (Stage)
open Growth.Private (Path Budget Evolution)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Terminal (rule)

variable {K : Channel (width m) B} {hc : Meet.Mixing.Interior K}
    {M : ℕ} {D₀ κ κ₀ δ d E : ℝ} {c : Calibration.Series β hc M D₀}
    {t : Balance.Track B ρ J b G} {f : Family ι B ν m}
    {p : Letters (Word B m)} {hp : Trace.Strict p}
    {s : List (Stage (Word B m × U))} {j j₀ L₀ : ℕ}

def laws (c : Calibration.Series β hc M D₀) (H : Word B m → Law B)
    (p : Letters (Word B m)) : ℕ → Letters B :=
  Nat.rec ((Trace.kernelSensor H).draw p) (fun i x => (c.channel i).push x)

namespace Family

def Calibrated (f : Family ι B ν m) (l : Filter ι) (c : Calibration.Series β hc M D₀) :=
  ∀ i z w y, Tendsto (fun j => ((f.rows j).rule i z w).mass y) l
    (𝓝 ((rule (c.interior i) 0 w).mass y))

theorem path [l.NeBot] (a : First l (f.trial t) (f.initial t) t hp)
    (hk : ρ.kernel = rule hc 0) (hb : Tier.Respects β K)
    (hκ : 0 < κ) (hfloor : ∀ w y, κ ≤ (ρ.kernel w).mass y / 2)
    (hh : Homogeneous p) (he : f.Expands l) (hs : f.Turns l β) (hc' : f.Calibrated l c) :
    Path l (f.trial t) t (f.record t) c (laws c ρ.kernel p) κ :=
  Growth.Private.path_of_first a hk hκ hfloor hh (Trace.linked ρ.kernel p).output
    (fun _ => rfl) (hs.equivariant t) hb (he.records t) hc'

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
