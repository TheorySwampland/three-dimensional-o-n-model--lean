module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Weight.Definition

/-! Read a family as a diagram. Its shape counts the items and marks,
and its reading is unchanged by a change of scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open Mobius.Table (Kit Sound diagram)

variable {n : ℕ} {A B C Δ : ℝ} {κ : Type} [Fintype κ] {K : Kernel 2} {k : Kit κ}

theorem endpoints_form (P : Fin n → ℕ) : Diagram.endpoints (form P) = n :=
  (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => P i = 0)).trans
    (Finset.card_univ.trans (Fintype.card_fin _))

theorem marks_form (P : Fin n → ℕ) : Diagram.marks (form P) = ∑ i, P i := by
  let s := chained P
  have hm : Finset.univ.image (pick s) = s := s.image_orderEmbOfFin_univ rfl
  change ∑ i : Fin s.card, (P (pick s i) - 1 + 1) = _
  calc
    _ = ∑ i : Fin s.card, P (pick s i) := Finset.sum_congr rfl fun i _ =>
      Nat.sub_add_cancel (Nat.pos_of_ne_zero (pick_chained P i))
    _ = ∑ j ∈ s, P j := by rw [← Finset.sum_image (pick s).injective.injOn,hm]
    _ = _ := Finset.sum_subset (Finset.subset_univ _) fun j hj h =>
      Classical.byContradiction fun h' => h (Finset.mem_filter.mpr ⟨hj,h'⟩)

theorem draw_scale (P : Fin n → ℕ) (x : Fin n → Item) (a : Spacing) :
    draw P (Item.scale a ∘ x) = Diagram.Normalize.data a.property 0 (draw P x) := by
  apply Prod.ext
  · funext i
    simp only [draw,Function.comp_apply,Diagram.Normalize.data,Diagram.Normalize.point,sub_zero]
    have hm (y : Item) : (Item.scale a y).pin =
        (a.val • y.pin.1,⟨a.val * y.pin.2.1.val,mul_pos a.property y.pin.2.1.property⟩,y.pin.2.2) :=
      by cases y <;> rfl
    exact hm _
  · funext i
    simp only [draw,Function.comp_apply,Diagram.Normalize.data,Diagram.Normalize.point,sub_zero]
    have hm (y : Item) : (Item.scale a y).seat =
        (a.val • y.seat.1,⟨a.val * y.seat.2.val,mul_pos a.property y.seat.2.property⟩) :=
      by cases y <;> rfl
    exact hm _

/-- The reading of a family as a marked diagram. -/
def plot (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (B : ℝ) (w : Family) : ℝ :=
  diagram K Δ k B (draw (kinds w) w.2)

theorem plot_scale (h : Sound K Δ k A B) (a : Spacing) {w : Family} (hw : Legal A B w.2) :
    plot K Δ k B ⟨w.1,Item.scale a ∘ w.2⟩ = plot K Δ k B w := by
  have he : kinds ⟨w.1,Item.scale a ∘ w.2⟩ = kinds w := funext fun i => Item.marks_scale a (w.2 i)
  unfold plot
  rw [he,draw_scale]
  exact h.diagram_scale a.property (valid_draw h.one_lt.le h.large h.ratio (fun _ => rfl) hw)

theorem measurable_plot (h : Sound K Δ k A B) :
    Measurable fun w : {w : Family // Legal A B w.2} => plot K Δ k B w.val :=
  measurable_drawn h.one_lt h.large h.ratio (F := fun _ => diagram K Δ k B) h.measurable

theorem plot_bound (h : Sound K Δ k A B)
    (hb : Diagram.Weight.Bound C (fun ω : Diagram.Graph A B => diagram K Δ k B ω.2.val))
    {w : Family} (hw : Legal A B w.2) :
    |plot K Δ k B w| ≤ C^w.1 * (B⁻¹)^(20 * count w.2) := by
  have ht := hb (graph h.one_lt.le h.large h.ratio ⟨w,hw⟩)
  change |plot K Δ k B w| ≤ C^Diagram.endpoints (form (kinds w)) *
    (B⁻¹)^(20 * Diagram.marks (form (kinds w))) at ht
  rw [endpoints_form,marks_form] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
