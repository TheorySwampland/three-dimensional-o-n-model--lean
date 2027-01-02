module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Certified
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Batch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Keep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Chart.Slot

/-! Fix all local scenes together with their enclosing scene, on one private state and one pair of weights. The central tests can be chosen after this data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset Filter
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining.Shield.Lattice (axis)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Volume (diameter size_le)
open scoped Classical Topology

variable {I : Type} {p : I → Spot} {d : I → ℕ} {m n : ℕ} {H t : ℝ}

open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (MeshScale)
open Shield.Cascade.Placement (rate)
open Experiment (Layout)
open Real (log)

variable {k i₀ R : ℕ} {L : Layout m} {C : ℝ}

open MeasureTheory StatisticalMechanics
open Shield.Lattice (Menu decay coefficient ranks span)
open Shield.Raw.Gate (low_cost)
open Chain.Scale.Report.Gain.Joining.Projection (costAt)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {N : ℕ} {η χ c₀ θ : ℝ}

open Shield.Lattice (Scene Query axis MeshScale probeAt gain theta)
open Shield.Lattice.Scene (maskAt)
open Shield.Layer (Sensor Issue)
open Shield.Layer.Issue (source)
open Shield.Raw (Weight Draw hits Evidence)
open Shield.Raw.Gate (Bundle)
open Shield.Frontier (reading moment)
open Shield.Cascade.Placement (rate shell)
open History (Stage Disclosure)
open Recovery.Letter (Word)
open Real (exp)
open Chain.Scale.Report.Gain

variable [Fintype I] {ℓ : ℕ} {σ : Sensor L}
    {B U : Type} [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    {s : List (Stage (Word B m × U))} {b₀ : U → B}
    {g : Menu ν m s.length η χ c₀} {i j : Position d} {c : Chart m n H t p d}
    {μ ϱ : Weight L.region (L.State B U)}

namespace Chart

variable [Nonempty B] [Nonempty U]

structure Trails (c : Chart m n H t p d) (s : List (Stage (Word B m × U))) (b₀ : U → B)
    (g : Menu ν m s.length η χ c₀) (ℓ k i₀ : ℕ) (σ : Sensor L)
    (μ ϱ : Weight L.region (L.State B U)) where
  pivot : Site
  covers : c.Covers pivot
  main : c.MainScene ℓ k i₀ g.minimum g.R pivot σ
  ring : ∀ i, c.RingScene ℓ k i₀ g.R i σ
  count : Position d → ℕ
  plan : ∀ i, (ring i).Plan g.step k g.d (2*c.u i) (count i)
  stable : main.Stable s b₀ g.step (maskAt L s.length) k g.d μ ϱ
  certified : ∀ i, (ring i).Certified s b₀ g.step k g.d μ ϱ

namespace Trails

variable (a : c.Trails s b₀ g ℓ k i₀ σ μ ϱ)

def bundle (i : Position d) := (a.ring i).alerts s b₀ g.step (a.plan i) μ ϱ

def hit := hits (probeAt a.main s b₀ g.step (maskAt L s.length) k g.d μ ϱ) (theta g.R)

theorem one [IsProbabilityMeasure μ.law] (h : Scheme g H t θ) (i : Position d) :
    (∫ x, (a.bundle i).score x ∂μ.law) ≤ θ :=
  (Scene.Stable.one (g := a.ring i) (c := g.step) (a.certified i).stable (a.plan i) (g.ample_test (h.raw_minimum c i))).trans
    (h.price _ (h.depth c i))

theorem total (h : Scheme g H t θ) (i : Position d) :
    Shield.Frontier.total (a.bundle i).lists (a.bundle i).q ≤ t^(-(24:ℝ)) :=
  ((a.ring i).alerts_total s b₀ g.step (a.plan i) μ ϱ).trans
    ((h.price _ (h.depth c i)).trans h.rate)

end Trails

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
