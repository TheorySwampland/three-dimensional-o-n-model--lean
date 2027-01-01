module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Table
public import Mathlib.LinearAlgebra.Quotient.Bilinear

/-! The product is the existing two-graph assembly with the original cutoff.
All invariance assertions concern tests of the priced point measures. -/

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

def slots (x y : N Graph) : Bool → N Graph := fun b => if b then y else x

def combine (x y : N Graph) : N Graph := M.collect s Bool (slots x y)

theorem combine_left (y : N Graph) : Pulls fun x => combine M s x y := by
  have h (x : N Graph) : slots x y = Function.update (slots 0 y) false x := by
    funext b
    cases b <;> simp [slots]
  have he : (fun x => combine M s x y) =
      fun x => M.collect s Bool (Function.update (slots 0 y) false x) :=
    funext fun x => congrArg (M.collect s Bool) (h x)
  rw [he]
  exact collect_pull M s _ _

theorem combine_right (x : N Graph) : Pulls (combine M s x) := by
  have h (y : N Graph) : slots x y = Function.update (slots x 0) true y := by
    funext b
    cases b <;> simp [slots]
  have he : combine M s x =
      fun y => M.collect s Bool (Function.update (slots x 0) true y) :=
    funext fun y => congrArg (M.collect s Bool) (h y)
  rw [he]
  exact collect_pull M s _ _

def binary : N Graph →ₗ[ℝ] N Graph →ₗ[ℝ] N Graph :=
  LinearMap.mk₂ ℝ (combine M s)
    (fun x y z => (combine_left M s z).add x y)
    (fun c x y => (combine_left M s y).smul c x)
    (fun x y z => (combine_right M s x).add y z)
    (fun c x y => (combine_right M s x).smul c y)

theorem combine_raw (g f : Graph) :
    combine M s (M.raw s g) (M.raw s f) = M.raw s (Patch.union g f) := by
  have h : slots (M.raw s g) (M.raw s f) = fun j => M.raw s (Patch.pair g f j) := by
    funext j
    cases j <;> rfl
  rw [combine,h,M.collect_raw]

def Symmetric (T : Table.Map Graph) :=
  ∀ g f, inventory g = inventory f → N.eval _ (M.raw s g) T = N.eval _ (M.raw s f) T

def kernel : Submodule ℝ (N Graph) where
  carrier := {x | ∀ T, Symmetric M s T → N.eval _ x T = 0}
  add_mem' := by
    intro x y hx hy T ht
    rw [map_add,_root_.add_apply,hx T ht,hy T ht,add_zero]
  zero_mem' := by
    intro T _
    rw [map_zero]
    rfl
  smul_mem' := by
    intro r x hx T ht
    rw [map_smul,_root_.smul_apply,hx T ht,smul_zero]

abbrev Space := (N Graph) ⧸ kernel M s

def project : N Graph →ₗ[ℝ] Space M s := (kernel M s).mkQ

theorem project_eq {x y : N Graph} :
    project M s x = project M s y ↔
      ∀ T, Symmetric M s T → N.eval _ x T = N.eval _ y T := by
  rw [← sub_eq_zero,← map_sub]
  have he : project M s (x-y) = 0 ↔ x-y ∈ kernel M s := Submodule.Quotient.mk_eq_zero _
  rw [he]
  change (∀ T, Symmetric M s T → N.eval _ (x-y) T = 0) ↔ _
  simp only [map_sub,_root_.sub_apply,sub_eq_zero]

theorem lift_raw {f g : N Graph → N Graph} (hf : Pulls f) (hg : Pulls g)
    (h : ∀ t, project M s (f (M.raw s t)) = project M s (g (M.raw s t))) (x : N Graph) :
    project M s (f x) = project M s (g x) := by
  refine (project_eq M s).mpr fun T ht => ?_
  exact congrFun (test_raw M s (hf T) (hg T) fun t => (project_eq M s).mp (h t) T ht) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end
