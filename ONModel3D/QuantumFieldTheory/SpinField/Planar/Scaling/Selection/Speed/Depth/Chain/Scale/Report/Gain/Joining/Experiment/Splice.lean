module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Pixels

/-! Use the exact tiles at central sites, charted pixels at remote sites,
and an inert law elsewhere. Cross-chart separation is checked before mixing. -/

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

namespace Pixels

variable {ℓ : ℕ} {Z : Finset Site} {g : Site → Site}

structure Patch (A : Type) [Fintype A] (g : Site → Site)
    (Z : Finset Site) (N ℓ : ℕ) where
  set : ∀ i, g i ∈ Z → g i ∉ box N → Finset Site
  law : ∀ i, g i ∈ Z → g i ∉ box N → SpinConfiguration 2 → Law A
  measurable : ∀ i hi hz a, Measurable fun σ => (law i hi hz σ).mass a
  support : ∀ i hi hz σ τ, (∀ j ∈ set i hi hz, σ j = τ j) → law i hi hz σ = law i hi hz τ
  disjoint : ∀ i j hi hj hu hv x, x ∈ set i hi hu → x ∈ set j hj hv → i = j
  avoids : ∀ i hi hz j, g j ∈ box N → ∀ x, x ∈ set i hi hz → x ∉ tile 0 ℓ j

namespace Patch

variable (q : Patch A g Z N ℓ) (P : Sensor A 0 ℓ) (σ₀ : SpinConfiguration 2)

def pins (i : Site) :=
  if h : g i ∈ box N then tile 0 ℓ i else if k : g i ∈ Z then q.set i k h else ∅

def readout (i : Site) (σ : SpinConfiguration 2) : Law A :=
  if h : g i ∈ box N then P.read σ i else if k : g i ∈ Z then q.law i k h σ else P.read σ₀ i

omit [Nonempty A] in
theorem separated (i j : Site) (x : Site) (hi : x ∈ q.pins i) (hj : x ∈ q.pins j) :
    i = j := by
  by_cases hu : g i ∈ box N <;> by_cases hv : g j ∈ box N
  · simp only [pins,dite_eq_left hu,dite_eq_left hv] at hi hj
    exact (mem_tile.mp hi).symm.trans (mem_tile.mp hj)
  · by_cases h : g j ∈ Z
    · simp only [pins,dite_eq_left hu,dite_eq_right hv,dite_eq_left h] at hi hj
      exact (q.avoids j h hv i hu x hj hi).elim
    simp [pins,h,hv] at hj
  · by_cases h : g i ∈ Z
    · simp only [pins,dite_eq_left hv,dite_eq_right hu,dite_eq_left h] at hi hj
      exact (q.avoids i h hu j hv x hi hj).elim
    simp [pins,h,hu] at hi
  by_cases h : g i ∈ Z
  · by_cases h' : g j ∈ Z
    · simp only [pins,dite_eq_right hu,dite_eq_right hv,dite_eq_left h,dite_eq_left h'] at hi hj
      exact q.disjoint i j h h' hu hv x hi hj
    simp [pins,h',hv] at hj
  simp [pins,h,hu] at hi

end Patch
end Pixels

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
