module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Forest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Sample

/-! Finite spin supports and their readings specify the whole bottom row.
Collect only the active supports into the physical spin region. -/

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
open Layout (forest)

structure Pixels (A : Type) [Fintype A] where
  pins : Site → Finset Site
  disjoint : ∀ i j z, z ∈ pins i → z ∈ pins j → i = j
  law : Site → SpinConfiguration 2 → Law A
  measurable : ∀ i a, Measurable (fun σ => (law i σ).mass a)
  support : ∀ i σ τ, (∀ z ∈ pins i, σ z = τ z) → law i σ = law i τ

namespace Pixels

variable (p : Pixels A)

def rawSites (m : ℕ) (Z : Finset Site) (k : ℕ) :=
  ((forest m Z ∅ 0).grow (k+1)).leaf

def region (m : ℕ) (Z : Finset Site) (k : ℕ) :=
  (rawSites m Z k).biUnion fun z => univ.biUnion fun d => p.pins (child m z d)

def layout (m : ℕ) (Z : Finset Site) (n k : ℕ) :=
  forest m Z (p.region m Z k) n

theorem leaves {L R : Layout m} (h : L.leaf = R.leaf) (n : ℕ) :
    (L.grow n).leaf = (R.grow n).leaf := by
  induction n with
  | zero => exact h
  | succ n ih =>
    change (L.grow n).leaves = (R.grow n).leaves
    rw [Layout.leaves,Layout.leaves,ih]

def readers (m : ℕ) (Z : Finset Site) (n k : ℕ) :
    Readers ((p.layout m Z n k).grow (k+1)) A where
  pins j := p.pins (child m j.1.val j.2)
  inside j := by
    rw [Layout.region_eq]
    have h : j.1.val ∈ rawSites m Z k := by
      rw [rawSites,← leaves (L := p.layout m Z n k) (R := forest m Z ∅ 0) rfl]
      exact j.1.property
    intro w hw
    exact mem_biUnion.mpr ⟨_,h,mem_biUnion.mpr ⟨_,mem_univ j.2,hw⟩⟩
  disjoint := by
    intro i j z hi hj
    have he := p.disjoint (child m i.1.val i.2) (child m j.1.val j.2) z hi hj
    have hv := mem_tile.mp (child_mem m i.1.val i.2)
    rw [he,mem_tile.mp (child_mem m j.1.val j.2)] at hv
    refine Prod.ext (Subtype.ext hv.symm) (Subtype.ext ?_)
    rw [child,child,hv] at he
    exact add_left_cancel he
  law j := p.law (child m j.1.val j.2)
  measurable _ := p.measurable _
  support _ := p.support _

end Pixels

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
