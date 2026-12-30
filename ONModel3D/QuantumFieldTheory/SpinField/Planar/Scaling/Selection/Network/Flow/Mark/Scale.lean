module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Leading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Total

/-! Dilating both ends keeps all old units and marks. The exterior separation requirements survive the change of scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Critical (Spacing)
open Letter.Period.Magnetic
open Short (lens lens_val)
open Slot (shrinkBy)

variable {B b : Spacing} {p q : ℕ} {w : Family}

def Exterior (w : Family) : Prop := Plain w ∧ Function.Injective (fun i => (w.2 i).center) ∧
  ∀ i, (w.2 i).center ≠ 0

theorem plain_scale (a : Spacing) (h : Plain w) : Plain (shrinkBy a w) :=
  fun i => (Item.marks_scale a (w.2 i)).trans (h i)

theorem Exterior.scale (h : Exterior w) (a : Spacing) : Exterior (shrinkBy a w) :=
  ⟨plain_scale a h.1,fun i j he => h.2.1 (smul_right_injective _ a.property.ne'
    (((Item.center_scale a (w.2 i)).symm.trans he).trans (Item.center_scale a (w.2 j)))),
    fun i => by
      change ((w.2 i).scale a).center ≠ 0
      rw [Item.center_scale]
      exact smul_ne_zero a.property.ne' (h.2.2 i)⟩

theorem scale_item (a b : Spacing) (x : Item) :
    (x.scale b).scale a = x.scale (a*b) := by
  cases x with
  | inl x =>
    exact congrArg Sum.inl
      (Prod.ext (smul_smul _ _ _) (Prod.ext (Subtype.ext (mul_assoc _ _ _).symm) rfl))
  | inr x =>
    exact congrArg Sum.inr
      (Prod.ext (smul_smul _ _ _) (Prod.ext (Subtype.ext (mul_assoc _ _ _).symm) rfl))

theorem scale_scale (a b : Spacing) (w : Family) :
    shrinkBy a (shrinkBy b w) = shrinkBy (a*b) w :=
  Sigma.ext rfl (heq_of_eq (funext fun i => scale_item a b (w.2 i)))

theorem scale_join (a : Spacing) (v w : Family) :
    shrinkBy a (join v w) = join (shrinkBy a v) (shrinkBy a w) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  cases i using Fin.addCases with
  | left i => simp only [shrinkBy,join,Function.comp_apply,Fin.append_left]
  | right i => simp only [shrinkBy,join,Function.comp_apply,Fin.append_right]

theorem scale_restore (B : Spacing) (j : ℕ) (w : Family) :
    shrinkBy (lens B j) (shrinkBy (dial B j) w) = w := by
  have he : lens B j * dial B j = Frame.unit.2 := by
    apply Subtype.ext
    change (B.val⁻¹)^j * B.val^(j:ℤ) = 1
    rw [zpow_natCast,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ B.property.ne')]
  rw [scale_scale,he]
  exact Sigma.ext rfl (heq_of_eq (funext fun i => scale_one one_pos (w.2 i)))

theorem scale_period (h : B.val^p = b.val^q) (j n : ℕ) (w : Family) :
    shrinkBy (lens B (p*n+j)) w = shrinkBy (lens B j) (shrinkBy (lens b (q*n)) w) := by
  rw [scale_scale]
  refine congrArg (fun t => shrinkBy t w) (Subtype.ext ?_)
  have he : (B.val⁻¹)^p = (b.val⁻¹)^q := by rw [inv_pow,inv_pow,h]
  rw [spacing_mul,lens_val,lens_val,lens_val,pow_add,pow_mul,he,pow_mul,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
