module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Family

/-! Assembly of an arbitrary nonempty finite family induces multiplication
in the same commutative algebra as assembly of two graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution

open Finset Network Network.Flow
open Mixed (Graph)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s : ℝ}

open Function
variable (M : Model F) (s : ℝ) {J : Type}

theorem product_raw (t : Finset J) (g : J → Graph) :
    ∃ h, inventory h = ∑ j ∈ t, inventory (g j) ∧
      project M s (M.raw s h) = ∏ j ∈ t, project M s (M.raw s (g j)) := by
  induction t using Finset.induction_on with
  | empty =>
    rw [sum_empty,prod_empty]
    exact ⟨vacuum,inventory_vacuum,project_unit M s⟩
  | @insert i t hi ih =>
    obtain ⟨h,ho,hp⟩ := ih
    refine ⟨Patch.union (g i) h,?_,?_⟩
    · rw [inventory_union,sum_insert hi,ho]
    rw [← combine_raw,project_product,hp,prod_insert hi]

variable [Fintype J] [Nonempty J]

theorem atom_product (g : J → Graph) :
    project M s (M.collect s J fun j => M.raw s (g j)) =
      ∏ j, project M s (M.raw s (g j)) := by
  obtain ⟨h,ho,hp⟩ := product_raw M s univ g
  rw [M.collect_raw,← hp]
  exact atom_eq M s ((inventory_pool g).trans ho.symm)

theorem project_collect (x : J → N Graph) :
    project M s (M.collect s J x) = ∏ j, project M s (x j) := by
  refine by_slots M s (fun _ _ => True)
    (fun y => project M s (M.collect s J y) = ∏ j, project M s (y j))
    x ?_ (fun g _ => atom_product M s g)
  intro y i h
  obtain ⟨v,hv⟩ := surjective M s (∏ j ∈ univ.erase i, project M s (y j))
  have he (z : N Graph) :
      (∏ j, project M s (update y i z j)) = project M s (combine M s z v) := by
    rw [project_product,hv,← mul_prod_erase _ _ (mem_univ i),update_self]
    refine congrArg (project M s z * ·) (prod_congr rfl fun j hj => ?_)
    rw [update_of_ne (mem_erase.mp hj).1]
  rw [he]
  exact lift_raw M s (collect_pull M s y i) (combine_left M s v)
    (fun g => (h g trivial).trans (he _)) (x i)

def read (T : Table.Map Graph) (hT : Symmetric M s T) : Space M s →ₗ[ℝ] ℝ :=
  (kernel M s).liftQ ((N.eval Graph).flip T).toLinearMap (fun _ hx => hx T hT)

theorem read_project (T : Table.Map Graph) (hT : Symmetric M s T) (x : N Graph) :
    read M s T hT (project M s x) = N.eval _ x T := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end
