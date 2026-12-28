module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Tests

/-! Weak matrix convergence on a total family determines the
strong action, provided both legs preserve physical membership. -/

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

namespace Cone

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)

variable {ι : Type*} {u : Ultrafilter ι} {P : Fiber} {F : Frame P (u : Filter ι)}
  {v w : ι → State} {x y z : P.E}


open Split (Carries)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)

variable {R : (ι → State) → P.E → Prop}
  {Y : ι → State →L[ℝ] State} {A : P.E →L[ℝ] P.E}

def Entries (R : (ι → State) → P.E → Prop) (u : Ultrafilter ι)
    (Y : ι → State →L[ℝ] State) (A : P.E →L[ℝ] P.E) : Prop :=
  ∀ v x, R v x → Reads R u (fun i => Y i (v i)) (A x)

theorem Entries.on_test (hr : Entries R u Y A) (ht : Tests F R)
    (hc : Carries F (fun i x => Y i x)) (hv : R v x) :
    Realizes F (fun i => Y i (v i)) (A x) :=
  ht.identify (hc _ ⟨_,ht.realizes v x hv⟩) (hr _ _ hv)

variable [CompleteSpace P.E]

theorem Entries.reverse (hr : Entries R u Y A) :
    Entries R u (fun i => adjoint (Y i)) (adjoint A) := by
  intro v x hx w y hy
  rw [adjoint_inner_left,real_inner_comm]
  exact (hr w y hy v x hx).congr fun i => by rw [adjoint_inner_left,real_inner_comm]

theorem Entries.forward (hr : Entries R u Y A) (ht : Tests F R)
    (hc : Carries F (fun i x => Y i x))
    (hd : Carries F (fun i x => adjoint (Y i) x)) (hv : Realizes F v x) :
    Realizes F (fun i => Y i (v i)) (A x) := by
  refine ht.identify (hc _ ⟨_,hv⟩) fun w y hw => ?_
  have h := hv.pair (hr.reverse.on_test ht hd hw)
  simpa only [adjoint_inner_right] using h

theorem Entries.acts (hr : Entries R u Y A) (ht : Tests F R)
    (hc : Carries F (fun i x => Y i x)) (hd : Carries F (fun i x => adjoint (Y i) x))
    (hp : ∀ x ∈ P.positive, A x ∈ P.positive) : Acts F Y A := by
  refine ⟨fun _ _ => hr.forward ht hc hd,?_,hp⟩
  intro v x hx
  refine hr.reverse.forward ht hd ?_ hx
  simpa only [ContinuousLinearMap.adjoint_adjoint] using hc

end Cone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
