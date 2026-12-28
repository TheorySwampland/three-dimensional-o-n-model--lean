module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Discretize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Adjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Track

/-! Specialize the magnetic board input to the Gibbs conditional
column and measurable partitions of the true spins. -/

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

namespace Gibbs

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)
open Mixing (PositivePlane)
open Split (Mask Operator actual Remote)
open Disk.Cone (Acts Member Realizes Separates)

variable {ι : Type*} {u : Ultrafilter ι} {N : ι → ℕ} {P : Fiber} [CompleteSpace P.E]
  {χ : P.Charge} {a : ℝ} {F : Frame P (u : Filter ι)} {A : P.E →L[ℝ] P.E}
  {r : P.E} {S : ∀ i, Mask (size a (N i))} {Y : ∀ i, Operator (S i)}
  {v : ℕ → ι → State}

/-- All conditional columns and regularizations in this table use
the true law on the original lattice. -/
def lattice (ha : 0 < a) (hn : ∀ i, 0 < N i) (h₀ : ∀ i, v 0 i = origin)
    (hp : PositivePlane F) (ho : Mixing.Order P χ) (hm : ∀ k, Member F (v k))
    (he : ∀ w, Member F w → Remote (u : Filter ι) (fun i => size_pos ha (hn i)) w)
    (hY : Acts F (fun i => actual (size_pos ha (hn i)) (Y i)) A)
    (hs : Separates P r)
    (hr : Realizes F (fun i => (column (S i)).reference (size_pos ha (hn i))) r)
    (hd : Discretizes F (fun i => size_pos ha (hn i)) Y) : Disk.Lattice u N a P χ where
  width i := size_pos ha (hn i)
  shell := S
  op := Y
  state := v
  vacuum := h₀
  frame := F
  positive := hp
  order := ho
  member := hm
  remote := he
  action := A
  acts := hY
  column i := Gibbs.column (S i)
  nonneg := .of_forall fun i => Gibbs.nonneg (S i)
  reference := r
  separates := hs
  limit := hr
  refinement := hd.refines

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
