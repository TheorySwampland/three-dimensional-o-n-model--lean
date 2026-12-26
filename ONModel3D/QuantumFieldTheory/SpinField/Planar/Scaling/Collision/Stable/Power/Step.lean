module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Power.Definition

/-! Reading a power one positive label at a time. Symmetry allows the
first inserted label to move past the remaining free slots. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable

variable {I J : Type} [Fintype J] {F : Data I}

theorem eval_zero (F : Data I) (x : J → I) (c : J → ℂ) (P N : List I) :
    eval F x c P N 0 = F P N := by
  rw [eval, Fintype.sum_unique]
  simp

theorem eval_succ (hs : Symmetric F) (x : J → I) (c : J → ℂ) (P N : List I) (k : ℕ) :
    eval F x c P N (k+1) = ∑ j, c j * eval F x c (x j :: P) N k := by
  rw [eval, ← (Fin.consEquiv (fun _ : Fin (k+1) => J)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    List.ofFn_succ, Function.comp_apply, List.cons_append, mul_assoc]
  exact congrArg (c j * ·) (congrArg ((∏ i, c (u i)) * ·)
    (hs.perm List.perm_middle.symm (List.Perm.refl N)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable
