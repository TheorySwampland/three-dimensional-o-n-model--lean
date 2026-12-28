module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Branch

/-! Transporting a tree on a set of labels to the same set inside a
larger label type. Only labels in the part are used by the product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction

open Finset Cumulant
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I J : Type} [DecidableEq I] [DecidableEq J] {A : Finset I}
  {R : ℕ} {a : ℝ} {t : Cumulant.Tree I} {u : Cumulant.Tree J} {e : I ↪ J}

private theorem product_map (y : J → LatticeBond) (he : e t.root = u.root)
    (hp : ∀ i ∈ A, i ≠ t.root → e (t.parent i) = u.parent (e i)) :
    u.product R a y (A.map e) = t.product R a (y ∘ e) A := by
  rw [Tree.product,Tree.product,sum_map]
  refine congrArg (fun z => Real.exp (a*z)) (sum_congr rfl fun i hi => ?_)
  rw [Tree.link,Tree.link,← he]
  by_cases h : i = t.root
  · rw [ite_eq_left h,ite_eq_left (congrArg e h)]
  · rw [ite_eq_right h,ite_eq_right (e.injective.ne h),← hp i hi h]
    rfl

theorem tree_map [Nonempty I] (e : I ↪ J) (y : J → LatticeBond) (A : Finset I)
    (R : ℕ) (a : ℝ) (P : ℝ → Prop) :
    (∃ u : Cumulant.Tree J, u.Fits (A.map e) ∧ P (u.product R a y (A.map e))) ↔
      ∃ t : Cumulant.Tree I, t.Fits A ∧ P (t.product R a (y ∘ e) A) := by
  let f := Function.invFun e
  have hf : Function.LeftInverse f e := Function.leftInverse_invFun e.injective
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨i,hi,he⟩ := mem_map.mp hu.1
    let t : Cumulant.Tree I := ⟨i, fun j => f (u.parent (e j)), fun j => u.rank (e j)⟩
    have hp (j) (hj : j ∈ A) (hne : j ≠ i) :
        u.parent (e j) ∈ A.map e ∧ u.rank (u.parent (e j)) < u.rank (e j) := by
      refine hu.2 (e j) (mem_map.mpr ⟨j,hj,rfl⟩) ?_
      rw [← he]
      exact e.injective.ne hne
    have ht (j) (hj : j ∈ A) (hne : j ≠ i) : e (t.parent j) = u.parent (e j) := by
      obtain ⟨l,_,hl⟩ := mem_map.mp (hp j hj hne).1
      change e (f _) = _
      rw [← hl,hf]
    refine ⟨t,⟨hi,?_⟩,?_⟩
    · intro j hj hne
      have h := hp j hj hne
      rw [← ht j hj hne] at h
      exact ⟨(mem_map' e).mp h.1,h.2⟩
    · rw [← product_map (t := t) (u := u) y he ht]
      exact h
  · rintro ⟨t,ht,h⟩
    let u : Cumulant.Tree J :=
      ⟨e t.root,fun j => e (t.parent (f j)),fun j => t.rank (f j)⟩
    have hp (i) (_ : i ∈ A) (_ : i ≠ t.root) : e (t.parent i) = u.parent (e i) := by
      simp only [u,hf _]
    refine ⟨u,⟨mem_map.mpr ⟨_,ht.1,rfl⟩,?_⟩,?_⟩
    · intro j hj hne
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
      have hi' : i ≠ t.root := fun h => hne (congrArg e h)
      obtain ⟨hmem,hr⟩ := ht.2 i hi hi'
      rw [← hp _ hi hi']
      exact ⟨mem_map.mpr ⟨_,hmem,rfl⟩,by simpa only [u,hf _] using hr⟩
    · rw [product_map (u := u) (t := t) y rfl hp]
      exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction
end
