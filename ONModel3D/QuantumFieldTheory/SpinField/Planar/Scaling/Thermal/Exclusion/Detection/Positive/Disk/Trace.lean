module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Board

/-! Both vacuum traces of a signed disk are propagated by the same
observed-plane heat operator and measured in the same Gibbs space. -/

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

namespace Table

open Cross.Plane (State heat)
open ContinuousLinearMap (adjoint)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {a : ℝ} (b : Table l N a)

theorem unit (i : ι) : ‖b.board.v 0 i‖ = 1 := by
  change ‖b.state 0 i‖ = 1
  rw [b.vacuum,origin_norm]

theorem bound : ∀ᶠ i in l, ‖b.board.v 0 i‖ ≤ 1 := .of_forall fun i => (b.unit i).le

theorem norm_signed (i : ι) : ‖b.board.signed i‖ ≤ 1 := (b.board.Y i).norm_pull (b.board.R i)

theorem norm_conjugate (i : ι) : ‖b.board.conjugate b.board.signed i‖ ≤ 1 := by
  rw [Board.conjugate,LinearIsometryEquiv.norm_map]
  exact b.norm_signed i

def forward (i : ι) (p : ℕ) : State := (heat ^ p) (adjoint (b.signed i) origin)

def backward (i : ι) (p : ℕ) : State := (heat ^ p) (b.signed i origin)

theorem first (i : ι) (p : ℕ) :
    Cross.vector b.board b.board.signed i p = Cross.Plane.embed (b.forward i p) := by
  change Cross.image Cross.Plane.rep ((heat ^ p) (adjoint (b.board.signed i) (b.state 0 i))) = _
  rw [b.signed_eq,b.vacuum,Cross.Plane.image_eq]
  rfl

theorem second (i : ι) (p : ℕ) :
    Cross.vector b.board (b.board.conjugate b.board.signed) i p =
      Cross.Plane.embed (b.backward i p) := by
  change Cross.image Cross.Plane.rep
    ((heat ^ p) (adjoint (adjoint (b.board.signed i)) (b.state 0 i))) = _
  rw [ContinuousLinearMap.adjoint_adjoint,b.signed_eq,b.vacuum,Cross.Plane.image_eq]
  rfl

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
