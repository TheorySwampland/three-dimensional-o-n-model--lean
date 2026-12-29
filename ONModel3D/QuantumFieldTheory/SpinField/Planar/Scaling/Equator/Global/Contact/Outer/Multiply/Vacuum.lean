module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Ring

/-! Sum conditional wave errors over the true ring distribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp

open Matrix Finset

variable {X U Y I : Type} [Fintype X] [Fintype U] [Fintype Y]
    [DecidableEq U] [DecidableEq I] {p : Matrix (X × U) Y ℝ}

theorem vacuum [Fintype I] (hp : ∀ x y, 0 ≤ p x y) (ht : ∑ x, ∑ y, p x y = 1)
    (a : X × U → I) {r : ℝ} (hr : 0 < r) :
    (∑ u, ∑ y, ∑ x, (Real.sqrt (p (x,u) y) -
      (clamp (conditional p u) (fun v => a (v,u)) r *ᵥ
        (fun v => Real.sqrt (p (v,u) y))) x)^2) ≤
      Label.ringLeft (Label.tag a) (fun w => p w.1 w.2) + r * Fintype.card I := by
  have h (u : U) := vacuum_bound (p := slice p u) (fun x y => hp (x,u) y)
    (conditional_nonneg hp u) (weight_nonneg hp u)
    (fun x => (weight_mul_conditional hp u x).symm) (fun v => a (v,u)) hr
  refine (sum_le_sum (s := univ) (fun u _ => h u)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_weight,ht,mul_one]
  refine add_le_add (le_of_eq ?_) le_rfl
  let F (w : (X × U) × Y) :=
    |p w.1 w.2 - Redraw.redrawLeft (Label.tag a) (row p) (fun z => p z.1 z.2) w|
  refine Eq.trans ?_ (Fintype.sum_prod_type_right F).symm
  rw [sum_comm]
  refine sum_congr rfl fun y _ => Eq.trans ?_
    (Fintype.sum_prod_type_right (fun xu => F (xu,y))).symm
  refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
  rw [slice_redraw hp a u x y]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp
end
