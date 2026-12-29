module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Survey

/-! Projection measurements and the one-sided angular relay. -/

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

namespace Gibbs.Mixture

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)
open Split (Mask Total)
open Disk.Cone (Tests)
open Gibbs.Window (Measurements cutoff cutoff_spec)

variable {ι : Type*} {P : Fiber} [CompleteSpace P.E]
  {u : Ultrafilter ι} {N : ι → ℕ} {a : ℝ} {ha : 0 < a}
  {F : Frame P (u : Filter ι)} {χ : P.Charge} {o : P.E}
  {R : (ι → State) → P.E → Prop} {r : P.E}

/-- A screen with finite capture suffices for strict positivity of
the angular reference measured through one finite window per mesh. -/
def Relay.survey (hn : ∀ i, 0 < N i) (hl : Tendsto N (u : Filter ι) atTop)
    (S : ∀ i, Mask (size a (N i))) (ht : Tests F R) (ho : R (fun _ => origin) o)
    (hp : Mixing.PositivePlane F) (hc : Mixing.Order P χ)
    (he : Total F (fun i => size_pos ha (hn i)))
    (hs : Separating R u o (fun i => size a (N i)))
    (hm : Measurements u R S (fun i => cutoff (S i) (size_pos ha (hn i))) r)
    (hx : ⟪r,o⟫_ℝ = ‖r‖^2) (hb : Relay u S) : Survey u N ha F χ o := by
  have hr := Window.reference (.of_forall fun i => cutoff_spec (S i) (size_pos ha (hn i)))
    hm ht ho hx (size_large ha hl) (fun i => size_pos ha (hn i))
  exact of_tight hn S ht ho hp hc he hs
    (fun w y hy => hr.pair (ht.realizes w y hy)) hx (hb.resampling.tight _)

end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
