module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Preparation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.GateLocal

/-! A uniformly bounded local contraction is physical once its
image of the vacuum is physical. This applies to every angular
cell and to the common Gibbs projection. -/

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

namespace Split

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)
open Disk.Cone (Realizes Member)

variable {ι : Type*} {u : Ultrafilter ι} {d : ι → ℕ} {hd : ∀ i, 1 ≤ d i}
  {P : Fiber} {F : Frame P (u : Filter ι)} {v : ι → State}


variable [CompleteSpace P.E] {S : ∀ i, Mask (d i)} {T : ι → State →L[ℝ] State}

theorem Total.carries (hp : Total F hd)
    (hl : ∀ i, (extension (hd i)).Local (T i)) (hb : ∀ i, ‖T i‖ ≤ 1)
    (hx : Member F (fun i => T i origin)) : Carries F (fun i x => T i x) := by
  intro w hw
  refine Disk.Cone.member_of_approx fun ε he => ?_
  obtain ⟨A,ha⟩ := hp.prepares hw he
  refine ⟨_,A.carries _ hx,?_⟩
  filter_upwards [ha,A.outside] with i hi ho
  have hc := ho ((extension (hd i)).reduce (T i)) origin
  rw [(extension (hd i)).exact_of_local (hl i)] at hc
  rw [hc,dist_eq_norm,← map_sub]
  refine ((T i).le_of_opNorm_le (hb i) _).trans ?_
  rw [one_mul,← dist_eq_norm,dist_comm]
  exact hi

theorem Total.invariant (hp : Total F hd)
    (hx : Member F (fun i => (Gibbs.column (S i)).reference (hd i))) :
    Gibbs.Invariant F S hd :=
  hp.carries (T := fun i => actual (hd i) (Gibbs.column (S i)).project)
    (fun i => (extension (hd i)).local_act _) (fun _ => norm_actual _ _) hx

theorem Total.magnetic {J : Type} {b : ∀ i, Gibbs.Bin (S i) J} (hp : Total F hd)
    (hx : ∀ j, Member F (fun i => (b i).gate j origin)) :
    Gibbs.Magnetic F b :=
  fun j => hp.carries (T := fun i => (b i).operator j)
    (fun i => (b i).gate_local j _) (fun i => (b i).operator_norm j) (hx j)

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
