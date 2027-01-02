module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Split

/-! Two disjoint sets of idle letters retain the original layout order when assigned jointly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset
open Roster (Words)
open scoped Classical

variable {C : Type} {T R X : Finset Site}

set_option maxHeartbeats 700000

structure Division (X T R : Finset Site) : Prop where
  union : X = T ∪ R
  apart : Disjoint T R

variable (h : Division X T R)

include h in
theorem Division.left : T ⊆ X := by rw [h.union]; exact subset_union_left

include h in
theorem Division.right : R ⊆ X := by rw [h.union]; exact subset_union_right

def bySite (X : Finset Site) (C : Type) : (Fin X.card → C) ≃ Words C X where
  toFun a i := a (X.equivFin i)
  invFun a i := a (X.equivFin.symm i)
  left_inv a := funext fun i => congrArg a (X.equivFin.apply_symm_apply i)
  right_inv a := funext fun i => congrArg a (X.equivFin.symm_apply_apply i)

def Division.pair (C : Type) : Words C X ≃ Words C T × Words C R where
  toFun a := (Roster.pull h.left a,Roster.pull h.right a)
  invFun y i := if e : i.val ∈ T then y.1 ⟨_,e⟩ else
    y.2 ⟨_,(mem_union.mp (h.union ▸ i.property)).resolve_left e⟩
  left_inv a := by
    funext i
    dsimp only
    split <;> rfl
  right_inv y := by
    apply Prod.ext
    · funext i
      exact dite_eq_left i.property
    funext i
    exact dite_eq_right fun e => disjoint_left.mp h.apart e i.property

def Division.arrange (C : Type) : (Fin X.card → C) ≃ Words C T × Words C R :=
  (bySite X C).trans (h.pair C)

def Division.place (c : Words C T) (e : Words C R) : Fin X.card → C :=
  (h.arrange C).symm (c,e)

theorem Division.at_left (c : Words C T) (e : Words C R) (i : ↥T) :
    h.place c e (X.equivFin ⟨i.val,h.left i.property⟩) = c i :=
  congrFun (congrArg Prod.fst ((h.arrange C).apply_symm_apply (c,e))) i

theorem Division.at_right (c : Words C T) (e : Words C R) (i : ↥R) :
    h.place c e (X.equivFin ⟨i.val,h.right i.property⟩) = e i :=
  congrFun (congrArg Prod.snd ((h.arrange C).apply_symm_apply (c,e))) i

include h in
theorem Division.sum [Fintype C] (f : (Fin X.card → C) → ℝ) :
    ∑ a, f a = ∑ c, ∑ e, f (h.place c e) := by
  rw [← (h.arrange C).symm.sum_comp,Fintype.sum_prod_type]
  rfl

theorem Division.map {D : Type} (f : C → D) (c : Words C T) (e : Words C R) :
    h.place (f ∘ c) (f ∘ e) = f ∘ h.place c e := by
  apply (h.arrange D).injective
  refine ((h.arrange D).apply_symm_apply (f ∘ c,f ∘ e)).trans ?_
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact congrArg f (h.at_left c e i).symm
  exact congrArg f (h.at_right c e i).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
