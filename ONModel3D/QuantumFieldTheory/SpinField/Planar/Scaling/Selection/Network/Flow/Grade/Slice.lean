module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Loss

/-! Discounting the mark price commutes with a width slice, its replacement, and every positive change of width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Table (Map)

variable {κ : Type} {F : Frame κ} {o : F.Tables} {V : Family → ℝ} (t : Gain F o)

def down : Map F.Tone →L[ℝ] Map F.Tone :=
  pullback id measurable_id (fun x => (t.a⁻¹)^total x.val.val)
    ((measurable_from_nat (f := fun n : ℕ => (t.a⁻¹)^n)).comp
      (measurable_total.comp (measurable_subtypeVal.comp measurable_subtypeVal)))
    zero_le_one fun x => by
      have h := (inv_pos.mpr (zero_lt_one.trans_le t.one)).le
      rw [abs_of_nonneg (pow_nonneg h _)]
      exact pow_le_one₀ h (inv_le_one_of_one_le₀ t.one)

theorem down_norm : ‖t.down‖ ≤ 1 := pullback_norm _ _ _ _ _ _

theorem down_apply (x : Map F.Tone) (i : F.Tone) :
    t.down x i = (t.a⁻¹)^total i.val.val * x i := rfl

theorem down_injective : Function.Injective t.down := by
  intro x y h
  ext i
  have he := congrArg (fun z : Map F.Tone => z i) h
  change t.down x i = t.down y i at he
  rw [down_apply,down_apply] at he
  exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero (zero_lt_one.trans_le t.one).ne')) he

theorem down_slice (u : Width) : t.down (F.slice t.sheet u) = F.slice o u := by
  refine Eq.trans (b := F.slice (discount t.one t.sheet) u) ?_ (congrArg (fun z => F.slice z u) t.base)
  ext i
  rfl

theorem down_widen {u v : ℝ} (h : u ≤ v) (x : Map F.Tone) :
    t.down (F.widen u v x) = F.widen u v (t.down x) := by
  ext i
  rw [down_apply,Frame.widen,Table.relax_apply_of_le _ _ _ h,
    Table.relax_apply_of_le _ _ _ h,down_apply,mul_left_comm]

theorem down_put (u : Width) (x : Map F.Tone) :
    discount t.one (F.put t.sheet u x) = F.put o u (t.down x) := by
  ext q
  by_cases h : ∃ i, F.lay u i = q
  · obtain ⟨i,rfl⟩ := h
    change (t.a⁻¹)^total i.val.val * F.put t.sheet u x (u,i.val) =
      F.put o u (t.down x) (u,i.val)
    rw [F.put_apply,F.put_apply,down_apply]
  have he : ∀ (z : F.Tables) (y : Map F.Tone), F.put z u y q = z q := by
    intro z y
    change z q + F.inject u (y - F.slice z u) q = z q
    rw [F.inject_other u _ h,add_zero]
  change (t.a⁻¹)^total q.2.val * F.put t.sheet u x q = _
  rw [he,he]
  exact congrArg (fun z : F.Tables => z q) t.base

theorem recover (X : Family → ℝ) : boost t.a (boost t.a⁻¹ X) = X := by
  funext w
  rw [boost,boost,inv_pow,mul_inv_cancel_left₀ (pow_ne_zero _ (zero_lt_one.trans_le t.one).ne')]

theorem steady (h : Steady F.cost F.period_pos o V) :
    Steady F.cost F.period_pos t.sheet (boost t.a V) := by
  intro u
  rw [← h u]
  have he := value_discount t.one F.cost F.period_pos t.sheet u.width
  rw [t.base] at he
  rw [he,t.recover]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
