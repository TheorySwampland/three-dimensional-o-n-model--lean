module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Opposite.Core
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Basic

/-! Opposite arrows on the second sheet of the double graph.
Project the endpoints to their sites and retain one short-pair
factor for each of the two vertical fields. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {g : Graph I E}
    {v w : I → ℝ} {hv : 0 ≤ v} {hw : 0 ≤ w} {R : Units I} {L u : ℝ}
    {d : ℕ} {p n s t : I → ℕ}

theorem oppositeTerm (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t)
    {i j : I} (hi : w i ≠ 0) (hj : w j ≠ 0) :
    R.Opposite v p n s t (Truncate.oppositeTerm g v w i j)
      (budget g v w d * R.a i * R.b j * R.H i j) := by
  refine h.opposite_of_weighted hf hi hj _ ?_
  intro p' n' s' t' α hα hp
  have hr := Weight.counted_le g (v+w) (add_nonneg hv hw)
    (fun x => α x.2) (fun y => R.b y.2) (fun x => hα x.2) (fun y => R.hb y.2)
    p' n' (s' + Pi.single j 1) (t' + Pi.single i 1)
    (fun x y hx hy => by
      rcases hp x.2 y.2 ((support_sheets hx).imp_right support_single)
        ((support_sheets hy).imp_right support_single) with hxy | ⟨hle,hclean,hsep⟩
      · exact (h.both x y).trans hxy
      refine (h.between x y ?_ hclean).trans hle
      rcases x with ⟨a,x⟩
      rcases y with ⟨b,y⟩
      change a ≠ b
      rintro rfl
      cases a
      · exact hsep (.inr ⟨support_single hx,support_single hy⟩)
      · exact hsep (.inl ⟨hx,hy⟩))
  refine hr.trans_eq ?_
  rw [Group.total_add,Group.total_single,← Nat.add_assoc,Weight.prod_add,Weight.prod_add,
    Weight.prod_single,Weight.prod_single]
  dsimp only
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control
