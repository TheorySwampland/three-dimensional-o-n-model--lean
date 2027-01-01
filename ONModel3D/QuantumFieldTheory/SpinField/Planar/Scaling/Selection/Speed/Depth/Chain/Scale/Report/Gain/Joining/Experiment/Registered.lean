module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Under
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Trial

/-! Identify the readings of the assembled trial separately on the flat chart
and under each given noncentral ancestor. -/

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

open Recovery.Layer.Band.Tree (child push)
variable {z : Site}

open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile tile)
open Recovery.Layer.Band.Tree (child_mem)
open Translation (Tilt)
open Layout (forest)

open Translation.Placement (ancestor ancestor_child)
open Recovery.Layer.Band.Tree (offset)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {κ η : ℝ} {R ℓ : ℕ} {τ δ D : ℝ}
    {T : Tilt (Word A m)}
    (q : Pixels.Patch A (ancestor m (k+2)) T.zone N ℓ)
    (P : Sensor A 0 ℓ) (σ₀ : SpinConfiguration 2)
    (h : T.Disk δ D) (ht : |τ| < δ)

namespace Pixels.Patch

local notation "a" => (Pixels.trial (graft q P σ₀) σ₀ h ht N R k)

theorem central (c : Profile ν r κ η k) (hl : c.scale = ℓ) (hp : c.sensor.read = P.read) :
    Profile.Local a c N := by
  refine Pixels.central (q.graft P σ₀) σ₀ h ht c ?_
  intro z hz d
  have hu : ancestor m (k+2) (child m z d) ∈ box N := by
    rw [ancestor_child]
    exact Reading.anchored.mpr hz
  obtain ⟨h₁,h₂⟩ := q.inside P σ₀ _ hu
  refine ⟨h₁.trans (congrArg (fun n => tile 0 n (child m z d)) hl.symm),?_⟩
  rw [hp]
  exact h₂

omit [MeasurableSingletonClass A] in
theorem lowest (H : Word A m → Law A) (z : Site)
    (hz : ancestor m (k+2) z ∈ T.zone ∪ box N) (σ : SpinConfiguration 2) :
    (a).lowest H σ z = (q.graft P σ₀).law z σ := by
  obtain ⟨hi,he⟩ := (a).lowest_under H hz σ
  refine he.trans ?_
  change (q.graft P σ₀).law (child m (index 0 m z) (offset m z)) σ = _
  exact congrArg (fun i => (q.graft P σ₀).law i σ) (add_sub_cancel _ _)

omit [MeasurableSingletonClass A] in
theorem original (H : Word A m → Law A) (z : Site) (hz : ancestor m (k+2) z ∈ box N)
    (σ : SpinConfiguration 2) : (a).lowest H σ z = P.read σ z :=
  (q.lowest (R := R) P σ₀ h ht H z (mem_union_right _ hz) σ).trans ((q.inside P σ₀ _ hz).2 _)

omit [MeasurableSingletonClass A] in
theorem remote (H : Word A m → Law A) (z : Site)
    (hz : ancestor m (k+2) z ∈ T.zone) (hn : ancestor m (k+2) z ∉ box N)
    (σ : SpinConfiguration 2) : (a).lowest H σ z = q.law z hz hn σ :=
  (q.lowest (R := R) P σ₀ h ht H z (mem_union_left _ hz) σ).trans (q.outside P σ₀ _ hz hn σ)

end Pixels.Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
