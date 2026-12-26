module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Fan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Filter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Limit

/-! Pair limits shared by a single short leg and by a mixture of
scales. The total mass vanishes, but the edge to the origin has unit
weight. The sign of the left group may be reversed independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter QFTInfra.Foundation
open Cloud (Stage cluster spot table)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Dose)
open scoped Topology

def mass (v : Dose) := Cloud.sum v (fun _ => 1)

def edge (ν : State) (z : UnitFn) (a : Stage) (v : Dose) :=
  (table ν z a.2 [spot 0 a] [v]).re

def direct (ν : State) (z : UnitFn) (c : ℝ) (a : Stage) (v : Dose) :=
  Descent.front ν z a.2 0 ((wall c).height a.2) (spot 0 a) v

def reverse (ν : State) (z : UnitFn) (c : ℝ) (a : Stage) (v : Dose) :=
  Descent.back ν z a.2 0 ((wall c).height a.2) (spot 0 a) v

structure Thin {ι : Type*} (L : Filter ι) (a : ι → Stage) (v : ι → Dose) : Prop where
  stage : Tendsto a L (cluster : Filter Stage)
  pos : ∀ᶠ i in L, 0 ≤ v i
  small : Tendsto (fun i => mass (v i)) L (𝓝 0)
  near : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, ∀ j ∈ (v i).support, ‖point (a i).2 j‖ ≤ ε

def outerEdge (g : ℝ) (i j : Bool) : ℝ :=
  if i then (if j then g else 1) else (if j then 1 else 0)

def innerEdge (i j : Bool) : ℝ :=
  if i = j then 0 else 1

structure Edges {ι : Type*} (L : Filter ι) (F G : ι → Stable.Data Bool) (g : ℝ) : Prop where
  surface : ∀ᶠ i in L, Descent.Surface (F i) (G i)
  direct : ∀ i j, Tendsto (fun t => (F t [i] [j]).re) L (𝓝 (outerEdge g i j))
  reverse : ∀ i j, Tendsto (fun t => (G t [i] [j]).re) L (𝓝 (innerEdge i j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
end
