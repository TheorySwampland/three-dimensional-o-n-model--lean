module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Survey

/-! Construct the projected reference in the physical survey
using finite conditional amplitudes at every lattice spacing. -/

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



namespace Window

def cutoff {h : ℕ} (S : Mask h) (hh : 1 ≤ h) : ℕ :=
  Nat.find (eventually_calibrated S hh).exists

theorem cutoff_spec {h : ℕ} (S : Mask h) (hh : 1 ≤ h) :
    Calibrated S (cutoff S hh) :=
  Nat.find_spec (eventually_calibrated S hh).exists

/-- A single finite readout for each lattice spacing suffices.
Its window is chosen by comparing finite likelihoods only. -/
def survey (hn : ∀ i, 0 < N i) (hl : Tendsto N (u : Filter ι) atTop)
    (S : ∀ i, Mask (size a (N i))) (ht : Tests F R) (ho : R (fun _ => origin) o)
    (hp : Mixing.PositivePlane F) (hc : Mixing.Order P χ)
    (he : Total F (fun i => size_pos ha (hn i)))
    (hs : Separating R u o (fun i => size a (N i)))
    (hm : Measurements u R S (fun i => cutoff (S i) (size_pos ha (hn i))) r)
    (hx : ⟪r,o⟫_ℝ = ‖r‖^2) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᶠ i in u, Buffered (S i) C) : Survey u N ha F χ o := by
  have hr := reference (.of_forall fun i => cutoff_spec (S i) (size_pos ha (hn i)))
    hm ht ho hx (size_large ha hl) (fun i => size_pos ha (hn i))
  exact of_buffer hn S ht ho hp hc he hs
    (fun w y hy => hr.pair (ht.realizes w y hy)) hx hC hb

end Window
end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
