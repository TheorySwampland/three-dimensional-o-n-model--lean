module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Pixels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Real

/-! Attach the actual positive weights to the finite layout and retain all
zero-priced cells required for the growing central chart. -/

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

namespace Pixels

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {κ η : ℝ} {R : ℕ} {τ δ D : ℝ}
    {T : Tilt (Word A m)} (p : Pixels A) (σ : SpinConfiguration 2)
    (h : T.Disk δ D) (ht : |τ| < δ)

def trial (R N k : ℕ) : Sample A m where
  layout := p.layout m (T.zone ∪ box R) N k
  separate := Layout.forest_separate
  depth := k
  readers := p.readers m (T.zone ∪ box R) N k
  boundary := σ
  prices := Prices.ofTilt _ T τ (fun z _ y => h.half ht z y)

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem factor (z : ↥(p.trial σ h ht R N k).layout.leaf) (x : Word A m) :
    (p.trial σ h ht R N k).prices.factor z x = (1+T.u z.val x τ).re := rfl

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem covers : T.zone ⊆ (p.trial σ h ht R N k).layout.leaf :=
  subset_union_left

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem regular (i : ℕ) (z : Site) :
    ((p.trial σ h ht R N k).layout.grow (k+1)).Regular i z := by
  let L := (p.trial σ h ht R N k).layout
  by_cases he : i ≤ k+1
  · exact L.regular_below he _
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show k+2 ≤ i by omega)
  rw [show i = k+1+(j+1) by omega]
  exact L.regular_above _ _ (Layout.regular_forest _ _)

theorem central (c : Profile ν r κ η k)
    (hp : ∀ z ∈ box (reach m (k+1) R), ∀ d,
      p.pins (child m z d) = tile 0 c.scale (child m z d) ∧
      ∀ σ, p.law (child m z d) σ = c.sensor.read σ (child m z d)) :
    Profile.Local (p.trial σ h ht R N k) c R :=
  ⟨subset_union_right,fun z hz _ d => hp z hz d⟩

end Pixels

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
