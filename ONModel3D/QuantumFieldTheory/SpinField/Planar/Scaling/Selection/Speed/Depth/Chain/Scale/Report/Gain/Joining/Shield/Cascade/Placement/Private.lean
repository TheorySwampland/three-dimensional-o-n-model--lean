module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Array

/-! Integrate independent private marks after grouping them into arbitrary disjoint blocks, including blocks of different sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement

open UniqueCFT.Report (Law)
open scoped Classical

variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
    {D : I → Type} [∀ i, Fintype (D i)] [DecidableEq J] [∀ i, DecidableEq (D i)]

theorem group_mean (p : J → Law B) (e : (Σ i, D i) ↪ J)
    (f : ∀ i, (D i → B) → ℝ) :
    (Law.array p).mean (fun y => ∏ i, f i (fun j => y (e ⟨i,j⟩))) =
      ∏ i, (Law.array (fun j => p (e ⟨i,j⟩))).mean (f i) := by
  let g := fun y : (Σ i,D i) → B => ∏ i, f i (fun j => y ⟨i,j⟩)
  let c : ((Σ i,D i) → B) ≃ (∀ i, D i → B) :=
    ⟨fun y i j => y ⟨i,j⟩,fun x j => x j.1 j.2,fun _ => rfl,fun _ => rfl⟩
  refine ((Precision.restrict_array p e).mean g).trans ?_
  simp only [Law.mean]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv c _ _ fun y => ?_
  change (∏ j : Σ i,D i, (p (e j)).mass (y j)) * g y =
    ∏ i, (∏ j, (p (e ⟨i,j⟩)).mass (y ⟨i,j⟩)) * f i (fun j => y ⟨i,j⟩)
  rw [Fintype.prod_sigma,Finset.prod_mul_distrib]

omit [Fintype I] in
theorem single_mean (p : J → Law B) (e : (Σ i, D i) ↪ J) (i : I)
    (f : (D i → B) → ℝ) :
    (Law.array p).mean (fun y => f (fun j => y (e ⟨i,j⟩))) =
      (Law.array (fun j => p (e ⟨i,j⟩))).mean f := by
  let a : D i ↪ J := ⟨fun j => e ⟨i,j⟩,fun _ _ he =>
    eq_of_heq (Sigma.mk.inj (e.injective he)).2⟩
  exact (Precision.restrict_array p a).mean f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
