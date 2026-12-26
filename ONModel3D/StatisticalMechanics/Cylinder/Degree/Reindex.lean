module

public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Occurrence
import Mathlib.Tactic

/-! Occurrences do not depend on the chosen finite set of tensor slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree

open Finset

variable {N d : ℕ+} {J : Type} {R : Action N d}

variable {K : Type}

def relabel (e : J ≃ K) : Tensor N J →ₗ[ℂ] Tensor N K where
  toFun x i := x (i ∘ e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem relabel_injective (e : J ≃ K) : Function.Injective (relabel (N := N) e) := by
  intro x y hxy
  funext i
  have ht := congrFun hxy (i ∘ e.symm)
  change x ((i ∘ e.symm) ∘ e) = y ((i ∘ e.symm) ∘ e) at ht
  simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using ht

variable [Fintype J] [DecidableEq J]

theorem relabel_rotate [Fintype K] [DecidableEq K] (e : J ≃ K)
    (g : GroupO N) (x : Tensor N J) :
    relabel e (rotate g x) = rotate g (relabel e x) := by
  funext i
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin N))) _ _ fun j => ?_
  change entry g i j * x (j ∘ e) = entry g (i ∘ e) (j ∘ e) * x (j ∘ e)
  exact congrArg (· * x (j ∘ e)) (e.prod_comp (fun a => (g.val (i a) (j a) : ℂ))).symm

theorem occurs_card {F : Carrier d →ₗ[ℂ] Tensor N J}
    (hf : Function.Injective F) (he : ∀ g v, F (R g v) = rotate g (F v)) :
    Occurs R (Fintype.card J) := by
  let e := Fintype.equivFin J
  refine ⟨(relabel e).comp F,(relabel_injective e).comp hf,fun g v => ?_⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,he,relabel_rotate]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Degree
end
