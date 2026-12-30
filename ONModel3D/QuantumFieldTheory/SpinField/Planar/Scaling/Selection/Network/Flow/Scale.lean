module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Dilations of families of items, and the space of all finite families. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Volume
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)

namespace Item

/-- Dilate an item. -/
def scale (a : Spacing) : Item → Item :=
  Sum.map (fun x => (a.val • x.1,⟨a.val * x.2.1.val,mul_pos a.property x.2.1.property⟩,x.2.2))
    fun x => (a.val • x.1,⟨a.val * x.2.1.val,mul_pos a.property x.2.1.property⟩,x.2.2)

variable (a : Spacing) (x : Item)

theorem center_scale : (x.scale a).center = a.val • x.center := by cases x <;> rfl
theorem first_scale : (x.scale a).first = a.val * x.first := by cases x <;> rfl
theorem marks_scale : (x.scale a).marks = x.marks := by cases x <;> rfl

theorem last_scale (B : ℝ) : (x.scale a).last B = a.val * x.last B := by
  cases x with
  | inl x => rfl
  | inr x => exact mul_assoc _ _ _

theorem hole_scale (A : ℝ) : (x.scale a).hole A = a.val * x.hole A := by
  cases x with
  | inl x => exact (mul_zero _).symm
  | inr x => exact mul_div_assoc _ _ _

theorem measurable_scale : Measurable (scale a) := by
  have h (γ : Type) [MeasurableSpace γ] : Measurable fun x : Point 2 × Spacing × γ =>
      (a.val • x.1,(⟨a.val * x.2.1.val,mul_pos a.property x.2.1.property⟩ : Spacing),x.2.2) :=
    (measurable_fst.const_smul a.val).prodMk
      (((measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)).const_mul a.val).subtype_mk.prodMk
        (measurable_snd.comp measurable_snd))
  exact (h (Fin 2)).sumMap (h ℕ)

theorem distance_scale (y : Item) :
    radius ((x.scale a).center - (y.scale a).center) = a.val * radius (x.center - y.center) := by
  rw [center_scale,center_scale,← smul_sub,Stress.Geometry.radius_smul a.property.le]

end Item

variable {A B : ℝ} {ι κ : Type*}

theorem free_scale (a : Spacing) (x y : Item) :
    Free A B (x.scale a) (y.scale a) ↔ Free A B x y := by
  have ha := a.property
  have h₁ : Apart A B (x.scale a) (y.scale a) ↔ Apart A B x y := by
    unfold Apart
    rw [Item.distance_scale,Item.last_scale,Item.last_scale,mul_left_comm A,mul_left_comm A,
      ← mul_add,mul_lt_mul_iff_right₀ ha]
  have h₂ (x y : Item) : Within A B (x.scale a) (y.scale a) ↔ Within A B x y := by
    unfold Within
    rw [Item.distance_scale,Item.last_scale,Item.hole_scale,mul_left_comm A,← mul_add,
      mul_lt_mul_iff_right₀ ha]
  exact or_congr h₁ (or_congr (h₂ x y) (h₂ y x))

theorem legal_scale (a : Spacing) (x : ι → Item) :
    Legal A B (Item.scale a ∘ x) ↔ Legal A B x :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ => free_scale a _ _

variable [Fintype ι] [Fintype κ]

theorem breadth_scale (a : Spacing) (x : ι → Item) :
    breadth B (Item.scale a ∘ x) = a.val * breadth B x := by
  have ha := a.property
  refine le_antisymm (breadth_le (mul_nonneg ha.le (breadth_nonneg B x)) (fun i => ?_)
    fun i j => ?_) ?_
  · change ((x i).scale a).last B ≤ _
    rw [Item.last_scale]
    exact mul_le_mul_of_nonneg_left (last_le_breadth B x i) ha.le
  · change radius (((x i).scale a).center - ((x j).scale a).center) ≤ _
    rw [Item.distance_scale]
    exact mul_le_mul_of_nonneg_left (distance_le_breadth B x i j) ha.le
  · rw [← le_div_iff₀' ha]
    refine breadth_le (div_nonneg (breadth_nonneg _ _) ha.le) (fun i => ?_) fun i j => ?_
    · rw [le_div_iff₀' ha,← Item.last_scale]
      exact last_le_breadth B (Item.scale a ∘ x) i
    · rw [le_div_iff₀' ha,← Item.distance_scale]
      exact distance_le_breadth B (Item.scale a ∘ x) i j

theorem count_scale (a : Spacing) (x : ι → Item) : count (Item.scale a ∘ x) = count x :=
  Finset.sum_congr rfl fun i _ => Item.marks_scale a (x i)

/-- The size of a family does not change under dilation. -/
theorem expense_scale (a : Spacing) (x : ι → Item) :
    expense B (Item.scale a ∘ x) = expense B x := by
  unfold expense
  rw [count_scale,breadth_scale]
  congr 1
  have h := omega_scale (fun i => (x i).center) (fun i => (x i).first) a.property
    (breadth_nonneg B x)
  unfold gaps
  rw [← h]
  congr 1
  · funext i; exact Item.center_scale a (x i)
  · funext i; exact Item.first_scale a (x i)

/-- All finite families. -/
abbrev Family := Σ n : ℕ, Fin n → Item

theorem measurable_family {E : Type*} [MeasurableSpace E] {f : Family → E}
    (h : ∀ n, Measurable fun x : Fin n → Item => f ⟨n,x⟩) : Measurable f :=
  fun _ he => MeasurableSpace.measurableSet_iInf.mpr fun n => h n he

theorem measurable_mk (n : ℕ) : Measurable fun x : Fin n → Item => (⟨n,x⟩ : Family) :=
  fun _ hU => MeasurableSpace.measurableSet_iInf.mp hU n

/-- Number the items of a family. -/
def pack (x : ι → Item) : Family := ⟨Fintype.card ι,x ∘ (Fintype.equivFin ι).symm⟩

theorem measurable_pack : Measurable (pack : (ι → Item) → Family) :=
  (measurable_mk _).comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
