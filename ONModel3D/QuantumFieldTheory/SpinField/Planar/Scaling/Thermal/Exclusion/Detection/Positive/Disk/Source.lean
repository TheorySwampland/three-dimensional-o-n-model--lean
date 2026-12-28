module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Scheme
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Cyclic

/-! Assemble an arbitrary trial list on a genuine lattice table
from scalar observations in a common frame. -/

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
open Split (Mask Operator actual Total)
open Disk.Cone (Tests Entries Reads Member Acts Realizes Separates)
open ContinuousLinearMap (adjoint)

variable {ι : Type*} {P : Fiber} [CompleteSpace P.E]

variable {u : Ultrafilter ι} {N : ι → ℕ} {a : ℝ} {ha : 0 < a}
  {F : Frame P (u : Filter ι)} {χ : P.Charge} {o : P.E} {X : P.E →L[ℝ] P.E}

namespace Survey

variable (s : Survey u N ha F χ o)

include s in
omit [CompleteSpace P.E] in
theorem origin_limit : Realizes F (fun _ => origin) o :=
  s.tests.realizes _ _ s.vacuum

theorem reference_limit : Realizes F
    (fun i => (column (s.shell i)).reference (size_pos ha (s.nonzero i))) s.reference :=
  s.tests.read_projection s.vacuum s.weak (fun _ => Gibbs.overlap _ _) s.overlap

theorem covers (hn : Tendsto N (u : Filter ι) atTop) :
    Covers F s.shell (fun i => size_pos ha (s.nonzero i)) :=
  (s.angles.generates s.tests s.vacuum s.exterior s.shell).covers (size_large ha hn)
    s.positive s.order ⟨_,s.origin_limit⟩ (s.exterior.invariant ⟨_,s.reference_limit⟩)
    s.separates s.reference_limit

end Survey

namespace Scheme

variable (b : Scheme u N ha F χ o X)

theorem acts :
    Acts F (fun i => actual (size_pos ha (b.nonzero i)) (b.op i)) X :=
  b.matrix.signed b.tests b.vacuum b.exterior b.forward b.back b.preserves

/-- Any countable physical trial list with the vacuum in slot zero
can be retained on the same genuine lattice table. -/
def lattice (v : ℕ → ι → State) (h₀ : ∀ i, v 0 i = origin)
    (hv : ∀ k, Member F (v k)) (hn : Tendsto N (u : Filter ι) atTop) :
    Lattice u N a P χ :=
  Gibbs.lattice ha b.nonzero h₀ b.positive b.order hv (fun _ => b.exterior.remote)
    b.acts b.separates b.reference_limit
    ((b.covers hn).discretizes ⟨_,b.reference_limit⟩ b.acts)

def plain (hn : Tendsto N (u : Filter ι) atTop) : Lattice u N a P χ :=
  b.lattice (fun _ _ => origin) (fun _ => rfl) (fun _ => ⟨_,b.origin_limit⟩) hn

end Scheme
end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
