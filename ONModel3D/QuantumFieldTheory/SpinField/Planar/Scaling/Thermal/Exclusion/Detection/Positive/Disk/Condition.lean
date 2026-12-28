module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Tight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Scheme

/-! A survey from conditional comparison, the scalar projection
test and the ordinary angular rectangle data. -/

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

/-- The strict positivity needed by a survey follows from a
one-sided conditional tail estimate on the original lattice. -/
def of_tight (hn : ∀ i, 0 < N i) (S : ∀ i, Mask (size a (N i)))
    (ht : Tests F R) (ho : R (fun _ => origin) o)
    (hp : Mixing.PositivePlane F) (hc : Mixing.Order P χ)
    (he : Total F (fun i => size_pos ha (hn i)))
    (hs : Separating R u o (fun i => size a (N i)))
    (hr : Reads R u (fun i => (column (S i)).reference (size_pos ha (hn i))) r)
    (hx : ⟪r,o⟫_ℝ = ‖r‖^2) (hb : Tight u S (fun i => size_pos ha (hn i))) :
    Survey u N ha F χ o where
  nonzero := hn
  shell := S
  probes := R
  tests := ht
  vacuum := ho
  positive := hp
  order := hc
  exterior := he
  angles := hs
  reference := r
  overlap := hx
  weak := hr
  separates := hb.lower.separates
    (ht.read_projection ho hr (fun _ => overlap _ _) hx) (ht.realizes _ _ ho)
    (.of_forall fun i => Split.Column.reference_light (nonneg (S i)) _)
    (hs.vacuum ht ho hp hc) hp hc

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
