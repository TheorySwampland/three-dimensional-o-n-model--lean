module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Nets
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Marked.Unit

/-! A single position bound for the full marked table, shared by
every choice of a short subtable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Marked

open Critical NonGaussian Scaling Filter QFTInfra.Foundation
open Response (mesh mesh_val)
open Mesh.Root (Nets)
open scoped Topology

open Variation

structure Setting (ν : Grid.Law) (W : Grid.Window) (z : Spacing → Spacing)
    (k n : ℕ) (h D : ℝ) (L : ℕ) : Prop where
  lattice : 0 < n
  fraction : 0 < h
  small : h ≤ 1
  large : 1 ≤ h * Real.exp L
  schedule : Report.Schedule ν W k (n * h) D L
  regular : ModestAt W k L
  radialCost : Report.floorCost radial 4 ≤ L
  radialRegular : ModestAt radial 4 L
  bounded : height ν z n h ≤ 2

def Positioned (N : Nets) (b : Bool) (w : Nets.Sample) (n L : ℕ) (Q : ℝ)
    (x y : Point 2) : Prop :=
  (∀ i : Grid.Net.Index N.k Q,
    radius ((mesh n).val • N.point w (b,i.val)) ≤ Real.exp L / 32) ∧
    ∀ i : Fin 2, radius (![x,y] i) ≤ Real.exp L / 32

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Marked
end
