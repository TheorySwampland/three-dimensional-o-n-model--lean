module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Family

/-! Generate the finite family from its lowest spin sensors. Later rows
are installed only after the unpriced sensor law has been computed. -/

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

structure Sample (A : Type) [Fintype A] (m : ℕ) where
  layout : Layout m
  separate : layout.Separate
  depth : ℕ
  readers : Readers (layout.grow (depth+1)) A
  boundary : SpinConfiguration 2
  prices : Prices layout A

namespace Sample

variable (a : Sample A m) (H : Word A m → Law A)

def bottom := a.readers.rows a.boundary (fun _ _ => H)

def base := (a.bottom H).top H

def raw (K : ℕ → Site → Word A m → Law A) : Rows a.layout A :=
  {a.base H with rule := K}

def restart (K : ℕ → Site → Word A m → Law A) : Restart (a.raw H K) H :=
  ((a.bottom H).extension H a.separate).replace _ rfl

theorem stored (K : ℕ → Site → Word A m → Law A) :
    (a.restart H K).rows.sensor = (a.bottom H).sensor := rfl

theorem reads (K : ℕ → Site → Word A m → Law A) :
    a.readers.pins.Reads (a.restart H K).rows :=
  a.readers.reads _ _

theorem original (K : ℕ → Site → Word A m → Law A) (hi : i ≤ a.depth) :
    (a.restart H K).rows.rule i = fun _ => H := by
  change ((a.bottom H).original H a.depth |>.replace a.depth K).rule i = _
  simp only [Rows.replace,Rows.original,ite_eq_left hi]

variable (g : ι → Sample A m) (hν : IsFreeBoundaryState betaChi ν)

def family (K : ι → ℕ → Site → Word A m → Law A) : Family ι A ν m where
  layout j := (g j).layout
  rows j := (g j).raw H (K j)
  prices j := (g j).prices
  free := hν

def baseline : Family ι A ν m where
  layout j := (g j).layout
  rows j := (g j).base H
  prices j := (g j).prices
  free := hν

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
