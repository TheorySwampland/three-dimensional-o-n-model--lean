module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Series

/-! All entrance and orbit estimates use the same spin trials, microscopic
law, calibrated channels and terminal rate. -/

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

structure Supply (l : Filter ι) (f : Family ι B ν m) (t : Balance.Track B ρ J b G)
    (c : Calibration.Series β hc M D₀) (s : List (Stage (Word B m × U)))
    (j₀ j L₀ : ℕ) (κ₀ κ δ d E : ℝ) (p : Letters (Word B m)) where
  readings : ∀ z, (f.volume t z).Readings
  arrives : Seed.Arrives l (fun z => ((f.volume t z).seed (readings z)).law) p
  homogeneous : Homogeneous p
  positive : 0 < κ₀
  lower : Lower p κ₀
  respects : Tier.Respects β K
  price : 0 < κ
  floor : ∀ w y, κ ≤ (ρ.kernel w).mass y / 2
  budget : Budget t s K hc δ d E
  expands : f.Expands l
  turns : f.Turns l β
  calibrated : f.Calibrated l c
  initial : Guarded l (f.initial t) b (History.initial s) j₀ L₀ d E
  grades : ∀ i, Guarded l (fun z => Growth.Private.frame t i (f.trial t z) (f.record t z))
    b s j L₀ d E
  screens : Growth.Screens l (f.trial t) L₀ d E

namespace Supply

variable (h : Supply l f t c s j₀ j L₀ κ₀ κ δ d E p)

include h in
theorem strict : Trace.Strict p := Meet.Reading.positive h.lower h.positive

theorem first : First l (f.trial t) (f.initial t) t h.strict :=
  h.expands.first h.readings h.arrives

variable [l.NeBot]

include h in
theorem evolution : Evolution l (f.trial t) t (f.record t) c (laws c ρ.kernel p)
    s j L₀ κ δ d E :=
  ⟨Family.path h.first h.budget.matchRule h.respects h.price h.floor h.homogeneous h.expands
    h.turns h.calibrated,h.budget,h.grades⟩

open Joining.Projection (common)

abbrev process := h.evolution.process

def entrance (F : ∀ n, Word (Word B m) n → ℝ) :
    Passage.Entrance h.process (common j₀ L₀ h.positive h.budget.price h.budget.rate h.budget.cost) :=
  h.evolution.source h.first h.initial h.homogeneous h.positive h.lower
    (Trace.linked ρ.kernel p).output F

theorem inspected : Growth.Inspected h.process L₀ d E := h.evolution.long h.screens

theorem initial_final (F : ∀ n, Word (Word B m) n → ℝ) :
    Joining.Derivative.Final (h.entrance F).strict (J ∘ History.single) b L₀ d E :=
  h.first.aligned.final h.initial

theorem final (i : ℕ) :
    Joining.Derivative.Final (h.process.strict i)
      (History.retarget t (rule (h.process.interior i) 0)) b L₀ d E :=
  h.evolution.final i

theorem rows (hD : 0 ≤ D₀) {k : ℕ} (hk : k ≤ M) :
    Precision.RowsAt h.process (width m) k D₀ :=
  Precision.rows_of_series c hD h.budget.matchRule (fun _ => rfl) hk

end Supply

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
