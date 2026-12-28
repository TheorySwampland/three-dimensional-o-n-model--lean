module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Calibrate

/-! Construct the full magnetic table from a zero-time physical
realization and its positive conditional columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)
open Mixing (PositivePlane)
open Split (Column Mask Operator actual Remote Refines)
open Disk.Cone (Acts Member Realizes Separates)

variable {ι : Type*} {u : Ultrafilter ι} {N : ι → ℕ} {P : Fiber}
  {χ : P.Charge} {a : ℝ} [CompleteSpace P.E]

/-- Independent zero-time data on the original lattice. The same
frame is used to realize the trial states, the exterior preparations,
the projected vacuum, and the action of the signed operator. -/
structure Lattice (u : Ultrafilter ι) (N : ι → ℕ) (a : ℝ) (P : Fiber)
    [CompleteSpace P.E] (χ : P.Charge) where
  width : ∀ i, 1 ≤ size a (N i)
  shell : ∀ i, Mask (size a (N i))
  op : ∀ i, Operator (shell i)
  state : ℕ → ι → State
  vacuum : ∀ i, state 0 i = origin
  frame : Frame P (u : Filter ι)
  positive : PositivePlane frame
  order : Mixing.Order P χ
  member : ∀ k, Member frame (state k)
  remote : ∀ v, Member frame v → Remote (u : Filter ι) width v
  action : P.E →L[ℝ] P.E
  acts : Acts frame (fun i => actual (width i) (op i)) action
  column : ∀ i, Column (shell i)
  nonneg : ∀ᶠ i in u, (column i).Nonneg
  reference : P.E
  separates : Separates P reference
  limit : Realizes frame (fun i => (column i).reference (width i)) reference
  refinement : Refines frame width column op

namespace Lattice

variable (b : Lattice u N a P χ) (hn : Tendsto N (u : Filter ι) atTop) (ha : 0 < a)

/-- The physical data yield the actual signed table, including its
exact slit, without postulating a lattice extension or cyclicity. -/
def table (hn : Tendsto N (u : Filter ι) atTop) (ha : 0 < a) : Table (u : Filter ι) N a :=
  Split.table b.width b.column b.op b.state b.vacuum
    (fun k => Cone.controls b.shell b.width (size_large ha hn) b.positive b.order
      b.separates b.limit (b.member k))
    (b.refinement.panel b.nonneg b.acts b.positive b.order)
    (Split.reachable b.acts b.remote b.member)

theorem signed (i : ι) :
    (b.table hn ha).board.signed i = actual (b.width i) (b.op i) :=
  (b.table hn ha).signed_eq i

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
