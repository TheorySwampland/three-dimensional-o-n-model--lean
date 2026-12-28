module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Clamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Frame

/-! Place a signed lattice operator, its adjoint, all trial vectors,
and the one-step heat law in the same magnetic board. -/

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

open Cross.Plane (State rep heat)
open Split (Mask Operator rim enlarge Approximates actual)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {a : ℝ}

theorem size_pos (ha : 0 < a) {n : ℕ} (hn : 0 < n) : 1 ≤ size a n := by
  exact Nat.ceil_pos.mpr (by positivity)

structure Table (l : Filter ι) (N : ι → ℕ) (a : ℝ) where
  width : ∀ i, 1 ≤ size a (N i)
  shell : ∀ i, Mask (size a (N i))
  op : ∀ i, Operator (shell i)
  state : ℕ → ι → State
  ref : ι → State
  vacuum : ∀ i, state 0 i = origin
  prepare : ∀ k, Domination.Controls l (fun i => rim (shell i) (width i) (ref i))
    (fun i => rim (shell i) (width i) (state k i))
  approx : Approximates l width op state ref

namespace Table

variable (b : Table l N a)

def board : Board l N a where
  H _ := State
  E i := Split.Space (b.shell i)
  Ω i := Split.Base (b.shell i)
  μ i := Split.law (b.shell i)
  B i := extension (b.width i)
  Y i := enlarge (b.op i)
  R i := rim (b.shell i) (b.width i)
  v := b.state
  w i := rim (b.shell i) (b.width i) (b.ref i)
  clamp := Split.clamp b.approx
  cyclic k := Domination.equivalent.mp (b.prepare k)
  L _ := heat
  rep _ := Cross.Plane.rep
  reverse _ := true
  slit := by
    refine .of_forall fun i T K hK hT => ?_
    rw [b.vacuum]
    exact Disk.slit (b.width i) T K hK hT

theorem isometry (i : ι) : Isometry (Cross.image (b.board.rep i)) :=
  Cross.Plane.isometry

def signed (i : ι) : State →L[ℝ] State := actual (b.width i) (b.op i)

theorem signed_eq (i : ι) : b.board.signed i = b.signed i :=
  Split.pull (b.width i) (b.op i)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
