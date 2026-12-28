module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Condition

/-! Recover the strict positivity used in the physical survey
from conditional information on finite angular squares. -/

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

variable {R : (ι → State) → P.E → Prop} {r : P.E}


/-- The survey need not postulate a cyclic projected reference.
A uniform bound on the four finite angular entropies in combination
is sufficient, together with the measured projection overlap. -/
def of_buffer (hn : ∀ i, 0 < N i) (S : ∀ i, Mask (size a (N i)))
    (ht : Tests F R) (ho : R (fun _ => origin) o)
    (hp : Mixing.PositivePlane F) (hc : Mixing.Order P χ)
    (he : Total F (fun i => size_pos ha (hn i)))
    (hs : Separating R u o (fun i => size a (N i)))
    (hr : Reads R u (fun i => (column (S i)).reference (size_pos ha (hn i))) r)
    (hx : ⟪r,o⟫_ℝ = ‖r‖^2) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ i in u, Buffered (S i) C) : Survey u N ha F χ o :=
  of_tight hn S ht ho hp hc he hs hr hx ((resampling_of_buffer hC hb).tight _)

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
