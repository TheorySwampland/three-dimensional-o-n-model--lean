module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Position

/-! Lower the protection within the range reserved for a single template. Positions, dimensions, costs and both periods stay fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

variable {κ ι : Type*} {F : Frame κ} {A B G : ℝ} {x y : Item}

theorem Pattern.Clear.lower {p : Pattern} {t : Critical.Spacing} (h : p.Clear G t)
    (hle : A ≤ G) : p.Clear A t :=
  fun i j hij => lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hle t.property.le) two_pos.le) (h i j hij)

theorem Fit.weaken (h : Fit F) (ha : 4096 ≤ A) (hle : A ≤ F.protect) :
    Fit {F with protect := A} :=
  ⟨ha,(pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 4096).trans ha) hle 2).trans_lt h.ratio,
    h.growth,(mul_le_mul_of_nonneg_right hle F.ends.unit.property.le).trans_lt h.tiny,
    fun i => (h.inner i).lower hle,fun i => (h.outer i).lower hle,h.low,h.high⟩

theorem Fit.minimum (h : Fit F) : Fit {F with protect := 4096} :=
  h.weaken le_rfl h.protect

theorem Item.last_positive (hB : 0 < B) (x : Item) : 0 < x.last B := by
  cases x with
  | inl x => exact x.2.1.property
  | inr x => exact mul_pos x.2.1.property (pow_pos hB _)

theorem Item.hole_lower (hA : 0 < A) (hle : A ≤ G) (x : Item) : x.hole G ≤ x.hole A := by
  cases x with
  | inl _ => exact le_rfl
  | inr x => exact div_le_div_of_nonneg_left x.2.1.property.le hA hle

theorem Apart.lower (h : Apart G B x y) (_hA : 0 < A) (hB : 0 < B)
    (hle : A ≤ G) : Apart A B x y :=
  lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right hle (x.last_positive hB).le)
    (mul_le_mul_of_nonneg_right hle (y.last_positive hB).le)) h

theorem Within.lower (h : Within G B x y) (hA : 0 < A) (hB : 0 < B)
    (hle : A ≤ G) : Within A B x y :=
  lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (x.last_positive hB).le))
    (lt_of_lt_of_le h (y.hole_lower hA hle))

theorem Free.lower (h : Free G B x y) (hA : 0 < A) (hB : 0 < B)
    (hle : A ≤ G) : Free A B x y :=
  h.imp (fun hr => hr.lower hA hB hle)
    (fun hr => hr.imp (fun hu => hu.lower hA hB hle) fun hu => hu.lower hA hB hle)

theorem Legal.lower {w : ι → Item} (h : Legal G B w) (hA : 0 < A) (hB : 0 < B)
    (hle : A ≤ G) : Legal A B w :=
  fun _ _ hij => (h hij).lower hA hB hle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
