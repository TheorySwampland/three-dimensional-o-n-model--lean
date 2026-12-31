module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Sample.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Build

/-! The energy experiment sees the same first letters as every later
record. The initial and subsequent laws are fixed by the channel series. -/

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

namespace Family

theorem Expands.first (h : f.Expands l)
    (g : ∀ j, (f.volume t j).Readings)
    (ha : Seed.Arrives l (fun j => ((f.volume t j).seed (g j)).law) p) :
    First l (f.trial t) (f.initial t) t hp := by
  refine Growth.Private.first_of_trial (fun j => (f.volume t j).seed (g j))
    (fun _ => Prod.snd) (fun j => (f.volume t j).paid_display) ?_ ha ?_
    (fun _ _ => rfl) (fun _ => Eventually.of_forall fun _ _ _ => rfl)
  · intro n
    refine Eventually.of_forall fun z ω => ?_
    change (box n).restrict (Reference.shift 0 ((f.volume t z).input ω.2)) =
      (box n).restrict ((f.volume t z).input ω.2)
    funext i
    simp [Reference.shift]
  exact fun N => (h.base N).mono fun z hz => (f.rows z).initial t (f.prices z) f.free hz

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
