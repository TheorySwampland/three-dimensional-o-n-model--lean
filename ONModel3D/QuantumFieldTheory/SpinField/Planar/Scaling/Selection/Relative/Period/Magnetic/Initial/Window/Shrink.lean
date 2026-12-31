module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Tensor

/-! Shrink a complete local measure without adding any marks.
The point identity fixes the normalization of the pushed measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Window

open Network Network.Flow MeasureTheory
open Slot (Room Mass Local point price price_pos scale shrinkBy)

variable {κ : Type} {F : Network.Flow.Frame κ} {u γ : ℝ} {η : Wide}
    (h : Room F u η γ) (n : ℕ)

def reduced (w : Local F u) : Local F u :=
  ⟨shrinkBy (scale F n) w.val,Mark.Book.valid_shrink h w.property n⟩

theorem measurable_reduced : Measurable (reduced h n) :=
  ((Slot.measurable_shrinkBy _).comp measurable_subtypeVal).subtype_mk

def ratio (η : Wide) (n : ℕ) (w : Local F u) :=
  price F η.val (shrinkBy (scale F n) w.val) / price F η.val w.val

theorem measurable_ratio : Measurable (ratio (F := F) (u := u) η n) :=
  ((Slot.measurable_price _ _).comp
    ((Slot.measurable_shrinkBy _).comp measurable_subtypeVal)).div
      ((Slot.measurable_price _ _).comp measurable_subtypeVal)

include h in
theorem ratio_bound (w : Local F u) :
    |ratio η n w| ≤ (scale F n).val^(-Placement.loss F η.val) := by
  have hb := Placement.place_price 0 (scale F n) w.property h.fit.one
    h.upper η.nonneg (Slot.scale_le_one F n)
  rw [Placement.place,Placement.translate_price] at hb
  rw [ratio,abs_of_pos (div_pos (price_pos _ _ _) (price_pos _ _ _)),div_le_iff₀ (price_pos _ _ _)]
  exact hb

def shrink : Mass F u →L[ℝ] Mass F u :=
  N.push (reduced h n) (ratio η n) (measurable_reduced h n) (measurable_ratio n)
    (Real.rpow_pos_of_pos (scale F n).property _).le (ratio_bound h n)

theorem shrink_point (w : Local F u) :
    shrink h n (point η w) = point η (reduced h n w) := by
  rw [point,map_smul,shrink,N.push_dirac,smul_smul,ratio,
    mul_div_cancel₀ _ (price_pos _ _ _).ne']
  rfl

theorem shrink_tested (L : Table.Map (Local F u)) :
    Tested (fun M => N.eval _ (shrink h n M) L) :=
  ⟨N.pull (reduced h n) (ratio η n) (measurable_reduced h n) (measurable_ratio n)
    (Real.rpow_pos_of_pos (scale F n).property _).le (ratio_bound h n) L,fun _ => rfl⟩

theorem shrink_product {m : ℕ} (S : Placement.Layout F u u m)
    (L : Table.Map (Local F u)) (Y : Fin m → Mass F u) (i : Fin m) :
    Tested (fun M => N.eval _ (shrink h n
      (S.product η h.fit.one h.upper (Function.update Y i M))) L) := by
  obtain ⟨P,hP⟩ := shrink_tested h n L
  obtain ⟨V,hV⟩ := product_tested S η h.fit.one h.upper Y i P
  exact ⟨V,fun M => (hP _).trans (hV M)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Window
end
