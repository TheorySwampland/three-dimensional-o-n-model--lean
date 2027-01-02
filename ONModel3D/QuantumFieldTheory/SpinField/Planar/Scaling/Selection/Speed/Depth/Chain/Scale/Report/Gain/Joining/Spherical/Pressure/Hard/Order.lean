module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Regroup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Mask
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity

/-! Count all orderings of each exact support, including the empty set.
Signed summands are permitted because repeated labels are excluded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Finset Reference
open Pressure.Geometry
open Atlas (Cell)
open Grid.Reading (isolate)
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ}

theorem arrange (f : (Fin n → I) → ℝ) (g : Finset I → ℝ)
    (hf : ∀ x, ¬Function.Injective x → f x = 0)
    (h : ∀ s ∈ univ.powersetCard n, ∀ e : Fin n ≃ ↥s, f (fun i => (e i).val) = g s) :
    (n.factorial:ℝ) * (∑ s ∈ univ.powersetCard n, g s) = ∑ x, f x := by
  let S := ↥((univ : Finset I).powersetCard n)
  let e (s : S) := (Finset.equivFinOfCardEq (mem_powersetCard.mp s.property).2).symm
  let R := S × Equiv.Perm (Fin n)
  let p (y : R) (i : Fin n) := (e y.1 (y.2 i)).val
  have he (y : R) : univ.image (p y) = y.1.val := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact (e y.1 _).property
    intro hi
    let v : ↥y.1.val := ⟨i,hi⟩
    refine mem_image.mpr ⟨y.2.symm ((e y.1).symm v),mem_univ _,?_⟩
    unfold p
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have hp : Function.Injective p := by
    rintro ⟨s,a⟩ ⟨t,b⟩ hab
    have hst : s = t := Subtype.ext ((he (s,a)).symm.trans
      ((congrArg (fun x => univ.image x) hab).trans (he (t,b))))
    subst t
    exact Prod.ext rfl (Equiv.ext fun i => (e s).injective (Subtype.ext (congrFun hab i)))
  have hm (x : Fin n → I) (hx : Function.Injective x) : x ∈ univ.image p := by
    have hcard : (univ.image x).card = n :=
      (card_image_of_injective _ hx).trans (card_univ.trans (Fintype.card_fin n))
    let s : S := ⟨univ.image x,mem_powersetCard.mpr ⟨subset_univ _,hcard⟩⟩
    let q : Fin n → ↥s.val := fun i => ⟨x i,mem_image_of_mem x (mem_univ _)⟩
    have hq : Function.Injective q := fun _ _ he => hx (congrArg Subtype.val he)
    let a := ((e s).symm ∘ q)
    let u : Equiv.Perm (Fin n) := Equiv.ofBijective a
      (Finite.injective_iff_bijective.mp ((e s).symm.injective.comp hq))
    refine mem_image.mpr ⟨(s,u),mem_univ _,funext fun i => ?_⟩
    exact congrArg Subtype.val ((e s).apply_symm_apply (q i))
  calc
    _ = ∑ y : R, f (p y) := by
      rw [Fintype.sum_prod_type,← Finset.sum_coe_sort _ g,Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hz (a : Equiv.Perm (Fin n)) : f (p (s,a)) = g s.val :=
        h s.val s.property (a.trans (e s))
      simp only [hz,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
    _ = ∑ x ∈ univ.image p, f x := (sum_image hp.injOn).symm
    _ = _ := sum_subset (subset_univ _) fun x _ hn => hf x fun hx => hn (hm x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
