module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Reflected.Measure

/-! Reflection on labels descends to the quotient. The proof keeps the
native pole in the inventory and treats arbitrary normal measures. -/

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

open Spherical.Projection
open Spherical.Projection.Reflected (reflect)
set_option maxHeartbeats 440000
def reflected (x : Item × Atlas.Space) : Item × Atlas.Space :=
  (Graph.mirrorItem x.1,Atlas.flip x.2)

theorem reflected_twice (x : Item × Atlas.Space) : reflected (reflected x) = x :=
  Prod.ext (Graph.mirror_twice _) (Atlas.flip_twice _)

theorem inventory_mirror (g : Graph) (x : Item × Atlas.Space) :
    inventory g.mirror x = inventory g (reflected x) := by
  unfold inventory
  refine sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  change reflected (entry g i) = x ↔ entry g i = reflected x
  constructor
  · intro h
    rw [← h,reflected_twice]
  intro h
  rw [h,reflected_twice]

theorem pull_reflect : Pulls reflect :=
  fun T => ⟨N.pre Graph.mirror Graph.measurable_mirror T,fun _ => rfl⟩

variable (M : Model F) (s : ℝ)

theorem reflect_kernel {x : N Graph} (hx : x ∈ kernel M s) : reflect x ∈ kernel M s := by
  intro T ht
  obtain ⟨S,hS⟩ := pull_reflect T
  change ∀ z, N.eval _ (reflect z) T = N.eval _ z S at hS
  rw [hS]
  refine hx S fun g f he => ?_
  rw [← hS,← hS,Reflected.raw,Reflected.raw]
  exact ht _ _ (funext fun z => by rw [inventory_mirror,inventory_mirror,he])

def change : Space M s →ₗ[ℝ] Space M s :=
  (kernel M s).liftQ ((project M s).comp reflect.toLinearMap) fun _ hx =>
    (Submodule.Quotient.mk_eq_zero _).mpr (reflect_kernel M s hx)

theorem change_project (x : N Graph) :
    change M s (project M s x) = project M s (reflect x) := rfl

theorem reflect_union (g f : Graph) :
    inventory (Patch.union g f).mirror = inventory (Patch.union g.mirror f.mirror) := by
  funext x
  rw [inventory_mirror,inventory_union,inventory_union,Pi.add_apply,Pi.add_apply,
    inventory_mirror,inventory_mirror]

theorem reflect_product (x y : N Graph) :
    project M s (reflect (combine M s x y)) =
      project M s (combine M s (reflect x) (reflect y)) := by
  refine lift_raw M s (pull_reflect.comp (combine_left M s y))
    ((combine_left M s (reflect y)).comp pull_reflect) (fun g => ?_) x
  refine lift_raw M s (pull_reflect.comp (combine_right M s (M.raw s g)))
    ((combine_right M s (reflect (M.raw s g))).comp pull_reflect) (fun h => ?_) y
  simp only [combine_raw,Reflected.raw]
  exact atom_eq M s (reflect_union g h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end
