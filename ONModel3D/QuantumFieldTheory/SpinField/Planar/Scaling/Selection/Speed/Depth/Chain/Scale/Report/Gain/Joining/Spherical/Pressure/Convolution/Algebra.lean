module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Product

/-! Combining normal graph measures descends to the quotient by all symmetric
measurable tests. The empty graph supplies the unit. -/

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

variable (M : Model F) (s : ℝ)

theorem atom_eq {g h : Graph} (he : inventory g = inventory h) :
    project M s (M.raw s g) = project M s (M.raw s h) :=
  (project_eq M s).mpr fun _ ht => ht g h he

theorem commute (x y : N Graph) :
    project M s (combine M s x y) = project M s (combine M s y x) := by
  refine lift_raw M s (combine_left M s y) (combine_right M s y) (fun g => ?_) x
  refine lift_raw M s (combine_right M s (M.raw s g)) (combine_left M s (M.raw s g))
    (fun h => ?_) y
  rw [combine_raw,combine_raw]
  exact atom_eq M s (by rw [inventory_union,inventory_union,add_comm])

theorem unit (x : N Graph) :
    project M s (combine M s (M.raw s vacuum) x) = project M s x := by
  refine lift_raw M s (combine_right M s _) identity (fun g => ?_) x
  rw [combine_raw]
  exact atom_eq M s (by rw [inventory_union,inventory_vacuum,zero_add])

theorem associate (x y z : N Graph) :
    project M s (combine M s (combine M s x y) z) =
      project M s (combine M s x (combine M s y z)) := by
  refine lift_raw M s ((combine_left M s z).comp (combine_left M s y))
    (combine_left M s (combine M s y z)) (fun f => ?_) x
  refine lift_raw M s ((combine_left M s z).comp (combine_right M s (M.raw s f)))
    ((combine_right M s (M.raw s f)).comp (combine_left M s z)) (fun g => ?_) y
  refine lift_raw M s (combine_right M s (combine M s (M.raw s f) (M.raw s g)))
    ((combine_right M s (M.raw s f)).comp (combine_right M s (M.raw s g))) (fun h => ?_) z
  simp only [combine_raw]
  exact atom_eq M s (by simp only [inventory_union,add_assoc])

theorem slice (y : N Graph) (T : Table.Map Graph) (hT : Symmetric M s T) :
    ∃ S, Symmetric M s S ∧ ∀ x, N.eval _ (combine M s x y) T = N.eval _ x S := by
  obtain ⟨S,hS⟩ := combine_left M s y T
  refine ⟨S,?_,hS⟩
  intro g f h
  rw [← hS,← hS]
  have ht := test_raw M s (combine_right M s (M.raw s g) T)
    (combine_right M s (M.raw s f) T) (fun k => by
      rw [combine_raw,combine_raw]
      exact hT _ _ (by rw [inventory_union,inventory_union,h]))
  exact congrFun ht y

theorem kernel_left {x : N Graph} (hx : x ∈ kernel M s) (y : N Graph) :
    project M s (combine M s x y) = 0 := by
  refine ((Submodule.Quotient.mk_eq_zero (kernel M s)).mpr ?_)
  intro T ht
  obtain ⟨S,hS,he⟩ := slice M s y T ht
  exact (he x).trans (hx S hS)

def product : Space M s →ₗ[ℝ] Space M s →ₗ[ℝ] Space M s :=
  LinearMap.liftQ₂ (kernel M s) (kernel M s) ((binary M s).compr₂ (project M s))
    (fun _ hx => LinearMap.ext fun y => kernel_left M s hx y)
    (fun x hx => LinearMap.ext fun y => (commute M s y x).trans (kernel_left M s hx y))

theorem product_apply (x y : N Graph) :
    product M s (project M s x) (project M s y) = project M s (combine M s x y) := rfl

theorem surjective : Function.Surjective (project M s) :=
  (kernel M s).mkQ_surjective

instance ring : CommRing (Space M s) where
  __ := (inferInstance : AddCommGroup (Space M s))
  mul := fun x y => product M s x y
  one := project M s (M.raw s vacuum)
  left_distrib x y z := map_add (product M s x) y z
  right_distrib x y z := DFunLike.congr_fun (map_add (product M s) x y) z
  zero_mul x := DFunLike.congr_fun (map_zero (product M s)) x
  mul_zero x := map_zero (product M s x)
  mul_comm x y := by
    obtain ⟨x,rfl⟩ := surjective M s x
    obtain ⟨y,rfl⟩ := surjective M s y
    exact commute M s x y
  one_mul x := by
    obtain ⟨x,rfl⟩ := surjective M s x
    exact unit M s x
  mul_one x := by
    obtain ⟨x,rfl⟩ := surjective M s x
    exact (commute M s x _).trans (unit M s x)
  mul_assoc x y z := by
    obtain ⟨x,rfl⟩ := surjective M s x
    obtain ⟨y,rfl⟩ := surjective M s y
    obtain ⟨z,rfl⟩ := surjective M s z
    exact associate M s x y z

instance algebra : Algebra ℝ (Space M s) := Algebra.ofModule
  (fun r x y => DFunLike.congr_fun (map_smul (product M s) r x) y)
  (fun r x y => map_smul (product M s x) r y)

theorem project_product (x y : N Graph) :
    project M s (combine M s x y) = project M s x * project M s y := rfl

theorem project_unit : project M s (M.raw s vacuum) = 1 := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end
