module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Twin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounds on a common fine-table reading at a given clump stage.
The sum of the two means pays one small coefficient for the entire
table. The alarm intersections are kept separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Reference
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [Nonempty A] [MeasurableSpace A] {p q : Letters A} {m n r R K : ℕ}
    {θ δ η t : ℝ} {T : Word A m → ℝ} {b : Bands K} {O N : Set (Word A R)}

/-- The separated selection on the finite word. -/
def crowd (p q : Letters A) (T : Word A m → ℝ) (θ δ : ℝ) (n K : ℕ) (g : ℝ) :
    Set (Word A R) :=
  {x | ¬ Sparse K g (trouble p q T θ δ n x)}

/-- At least one clump test is positive in the summation box. -/
def alarmSet (p q : Letters A) (T : Word A m → ℝ) (θ δ η : ℝ) (n : ℕ) (b : Bands K) :
    Set (Word A R) :=
  ⋃ z ∈ box n, ⋃ j ∈ univ, ⋃ e ∈ univ, occurs p q T θ δ η b z j e

theorem clean_of_negative {x : Word A R} (hc : x ∉ crowd p q T θ δ n K b.gap)
    (ha : x ∉ alarmSet p q T θ δ η n b) : clean p q T n θ δ η b x :=
  ⟨not_not.mp hc, fun z hz j e he => ha (Set.mem_iUnion₂.mpr ⟨z, hz,
    Set.mem_iUnion₂.mpr ⟨j, mem_univ _, Set.mem_iUnion₂.mpr ⟨e, mem_univ _, he⟩⟩⟩)⟩

variable [Fintype A] {F : Word A R → ℝ}

theorem alarm_amount (hF : ∀ x, 0 ≤ F x) :
    amount p q F (alarmSet p q T θ δ η n b) ≤
      ∑ z ∈ box n, ∑ j, ∑ e, amount p q F (occurs p q T θ δ η b z j e) := by
  refine (amount_family _ _ hF _ _).trans (sum_le_sum fun z _ => ?_)
  refine (amount_family _ _ hF _ _).trans (sum_le_sum fun j _ => ?_)
  exact amount_family _ _ hF _ _

/-- A full table reading is bounded by its two means and the
intersections with the exceptional ring and the previous tests. -/
theorem Screen.upper (h : Screen p q T θ δ t r n O N)
    (hp : ∀ x, 0 < entries p (box R) x) (hq : ∀ x, 0 < entries q (box R) x)
    (hF : ∀ x, 0 ≤ F x) (hF' : ∀ x, F x ≤ 1) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (hr : r + m + b.span ≤ n) :
    |gross p F - gross q F| ≤
      ((K : ℝ)*η + ((box n).card : ℝ)*δ + t) * (gross p F + gross q F) +
      (amount p q F O + both p q (box R) N + both p q (box R) (crowd p q T θ δ n K b.gap) +
        ∑ z ∈ box n, ∑ j, ∑ e, amount p q F (occurs p q T θ δ η b z j e)) := by
  let C : Set (Word A R) := crowd p q T θ δ n K b.gap
  let U : Set (Word A R) := alarmSet p q T θ δ η n b
  have h₁ := (amount_union p q hF O N).trans (add_le_add le_rfl (amount_both p q hF' N))
  have h₂ := (amount_union p q hF (O ∪ N) C).trans (add_le_add h₁ (amount_both p q hF' C))
  have h₃ := (amount_union p q hF (O ∪ N ∪ C) U).trans
    (add_le_add h₂ (alarm_amount (T := T) (b := b) hF))
  refine le_trans (gross_le hF (by positivity) ?_) (add_le_add le_rfl h₃)
  intro x hx
  have hc := clean_of_negative (p := p) (q := q) (T := T) (n := n) (b := b) (θ := θ)
    (δ := δ) (η := η) (x := x) (fun he => hx (.inl (.inr he))) (fun he => hx (.inr he))
  exact h.small hη hδ hr (fun he => hx (.inl (.inl (.inl he))))
    (fun he => hx (.inl (.inl (.inr he)))) hc (hp x) (hq x)

variable [MeasurableSingletonClass A]

theorem clean_cost (p q : Letters A) (T : Word A m → ℝ) (θ δ η : ℝ) (n R : ℕ) (b : Bands K) :
    (∑ x : Word A R with ¬ clean p q T n θ δ η b x, entries p (box R) x) +
      (∑ x : Word A R with ¬ clean p q T n θ δ η b x, entries q (box R) x) ≤
    both p q (box R) (crowd p q T θ δ n K b.gap) +
      ∑ z ∈ box n, ∑ j, ∑ e, both p q (box R) (occurs p q T θ δ η b z j e) := by
  let C : Set (Word A R) := crowd p q T θ δ n K b.gap
  let U : Set (Word A R) := alarmSet p q T θ δ η n b
  have hu : both p q (box R) U ≤
      ∑ z ∈ box n, ∑ j, ∑ e, both p q (box R) (occurs p q T θ δ η b z j e) := by
    refine (both_family _ _ _ _).trans (sum_le_sum fun z _ => ?_)
    refine (both_family _ _ _ _).trans (sum_le_sum fun j _ => ?_)
    exact both_family _ _ _ _
  refine le_trans ?_ ((both_union p q C U).trans (add_le_add le_rfl hu))
  generalize heq : C ∪ U = W
  rw [both_eq, ← sum_add_distrib]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => mem_filter.mpr ⟨mem_univ _, ?_⟩)
    (fun _ _ _ => add_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg)
  rw [← heq]
  by_contra hc
  exact (mem_filter.mp hx).2 (clean_of_negative (fun he => hc (Or.inl he)) (fun he => hc (Or.inr he)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
