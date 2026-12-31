module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Family

/-! Recoloring a local diagram preserves its price. The sign of all source legs is a measurable cocycle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit

open Recovery.Letter.Restart.Symmetry (Signed)
open Slot (Local)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u : ℝ}
    (g h : Signed (Fin 2))

theorem price_turn (η : ℝ) (w : Local F u) :
    Slot.price F η (turn g w).val = Slot.price F η w.val := by
  have hm (x : Item) : (changeItem g x).marks = x.marks := by cases x <;> rfl
  have hc (x : Item) : (changeItem g x).center = x.center := by cases x <;> rfl
  have hf (x : Item) : (changeItem g x).first = x.first := by cases x <;> rfl
  simp only [Slot.price,Slot.size,count,gaps,turn,permute,Function.comp_apply,hm,hc,hf]
  rfl

theorem measurable_turn : Measurable (turn (F := F) (u := u) g) := by
  have hc : Measurable (changeItem g) := by
    have hr : Measurable (recolor g) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_of_countable g.perm).comp (measurable_snd.comp measurable_snd)))
    exact (measurable_inl.comp hr).sumElim measurable_inr
  have hp : Measurable (permute g) :=
    measurable_family fun n => (measurable_mk n).comp (measurable_pi_iff.mpr
      fun i => hc.comp (measurable_pi_apply i))
  exact (hp.comp measurable_subtypeVal).subtype_mk

theorem measurable_polarity : Measurable (polarity g) := by
  let f (x : Item) := if x.marks = 0 then g.sign x.pin.2.2 else 1
  have hf : Measurable f := Measurable.ite (measurableSet_eq_fun Item.measurable_marks
    measurable_const) ((measurable_of_countable g.sign).comp
      ((measurable_snd.comp measurable_snd).comp Item.measurable_pin)) measurable_const
  exact measurable_family fun n => Finset.measurable_fun_prod
    (f := fun i (w : Fin n → Item) => f (w i)) Finset.univ (fun i _ => hf.comp (measurable_pi_apply i))

theorem abs_sign (i : Fin 2) : |g.sign i| = 1 := by
  unfold Signed.sign
  split <;> simp

theorem abs_polarity (w : Family) : |polarity g w| = 1 := by
  rw [polarity,Finset.abs_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  split
  · exact abs_sign g _
  exact abs_one

theorem turn_mul (w : Local F u) : turn g (turn h w) = turn (g*h) w := by
  refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun i => ?_)))
  change changeItem g (changeItem h (w.val.2 i)) = changeItem (g*h) (w.val.2 i)
  cases w.val.2 i <;> rfl

theorem polarity_mul (w : Family) :
    polarity (g*h) w = polarity h w * polarity g (permute h w) := by
  unfold polarity permute
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  cases w.2 i with
  | inl z => exact sign_mul g h z.2.2
  | inr z => exact (one_mul _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit
end
