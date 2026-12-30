module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Draw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A legal family is a valid diagram, and a Borel function of diagrams is a
Borel function of families. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Diagram (Node Shape Data Drawing Valid region gap lower upper)

variable {n : ℕ} {P : Fin n → ℕ} {x : Fin n → Item} {A B : ℝ}

private theorem raise (hA : 0 < A) (hB : 1 ≤ B) (hAB : A^2 < B) {f : ℝ} (hf : 0 < f) {i j : ℕ}
    (h : i < j) : A * (f * B^i) < f * B^j / A := by
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  rw [lt_div_iff₀ hA]
  have h₁ : B^i * B ≤ B^j := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hB h
  calc
    A * (f * B^i) * A = f * (B^i * A^2) := by ring
    _ < f * (B^i * B) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hAB (pow_pos hB₀ i)) hf
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hf.le

private theorem rise (hA : 0 < A) (hB : 1 ≤ B) (hAB : A^2 < B) {i j : Node (form P)}
    (h : owner P i = owner P j) (hr : rank P i < rank P j) :
    upper A B (draw P x) i < lower A B (draw P x) j := by
  cases j with
  | inl j => exact absurd hr (Nat.not_lt_zero _)
  | inr j =>
    change A * Diagram.size B (draw P x) i < Diagram.size B (draw P x) (.inr j) / A
    rw [size_draw,size_draw,h]
    exact raise hA hB hAB (Item.first_pos _) hr

private theorem region_rise (hA : 0 < A) (hB : 1 ≤ B) (hAB : A^2 < B) {i j : Node (form P)}
    (h : owner P i = owner P j) (hr : rank P i < rank P j) :
    Disjoint (region A B (draw P x) i) (region A B (draw P x) j) := by
  refine Set.disjoint_left.mpr fun z hi hj => ?_
  have h₁ := hi.2
  have h₂ := hj.1
  rw [center_draw,h] at h₁
  rw [center_draw] at h₂
  exact absurd (h₂.trans h₁) (not_le.mpr (rise hA hB hAB h hr))

/-- The data of a legal family are valid. -/
theorem valid_draw (hA : 1 ≤ A) (hB : 1 ≤ B) (hAB : A^2 < B) (hP : ∀ i, (x i).marks = P i)
    (hL : Legal A B x) : Valid A B (draw P x) := by
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hfree {i j : Fin n} (h : i ≠ j) : Disjoint ((x i).shell A B) ((x j).shell A B) :=
    Item.shell_disjoint (hL h)
  constructor
  · intro i j hij
    by_cases h : owner P i = owner P j
    · rcases lt_trichotomy (rank P i) (rank P j) with hr | hr | hr
      · exact region_rise hA₀ hB hAB h hr
      · exact absurd (owner_injective h hr) hij
      · exact (region_rise hA₀ hB hAB h.symm hr).symm
    · exact (hfree h).mono (region_shell hA₀ hB hP i) (region_shell hA₀ hB hP j)
  · intro i j k
    have hs : gap A B (draw P x) i j ⊆ (x (pick (chained P) i)).shell A B := fun z hz => by
      have h₁ := hz.1
      have h₂ := hz.2
      have hc := center_draw (x := x) (.inr ⟨i,j.castSucc⟩ : Node (form P))
      change ((draw P x).2 i).1 = (x (pick (chained P) i)).center at hc
      rw [hc] at h₁ h₂
      have h₃ := hole_lower hA₀ hB hP (.inr ⟨i,j.castSucc⟩ : Node (form P))
      have h₄ := size_le hB hP (.inr ⟨i,j.succ⟩ : Node (form P))
      have hp := Diagram.positive (zero_lt_one.trans_le hB) (draw P x) (.inr ⟨i,j.castSucc⟩)
      have hq := Diagram.positive (zero_lt_one.trans_le hB) (draw P x) (.inr ⟨i,j.succ⟩)
      have h₅ : lower A B (draw P x) (.inr ⟨i,j.castSucc⟩) ≤ upper A B (draw P x) (.inr ⟨i,j.castSucc⟩) :=
        (div_le_self hp.le hA).trans (le_mul_of_one_le_left hp.le hA)
      have h₆ : lower A B (draw P x) (.inr ⟨i,j.succ⟩) ≤ A * (x (pick (chained P) i)).last B :=
        ((div_le_self hq.le hA).trans h₄).trans
          (le_mul_of_one_le_left (Item.last_pos hB _).le hA)
      exact ⟨(h₃.trans h₅).trans h₁.le,h₂.le.trans h₆⟩
    by_cases h : pick (chained P) i = owner P k
    · refine Set.disjoint_left.mpr fun z hz hk => ?_
      have hc := (center_draw (x := x) k).trans ((congrArg (fun i => (x i).center) h.symm).trans
        (center_draw (x := x) (.inr ⟨i,j.castSucc⟩ : Node (form P))).symm)
      have h₁ : upper A B (draw P x) (.inr ⟨i,j.castSucc⟩) < radius (z - Diagram.center (draw P x) k) := by
        rw [hc]
        exact hz.1
      have h₂ : radius (z - Diagram.center (draw P x) k) < lower A B (draw P x) (.inr ⟨i,j.succ⟩) := by
        rw [hc]
        exact hz.2
      rcases Nat.lt_or_ge j.val (rank P k) with hr | hr
      · refine absurd (hk.1.trans_lt h₂) (not_lt.mpr ?_)
        cases k with
        | inl k => exact absurd hr (Nat.not_lt_zero _)
        | inr k =>
          change Diagram.size B (draw P x) (.inr ⟨i,j.succ⟩) / A ≤ Diagram.size B (draw P x) (.inr k) / A
          rw [size_draw,size_draw,← h]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hB hr) (Item.first_pos _).le) hA₀.le
      · refine absurd (h₁.trans_le hk.2) (not_lt.mpr ?_)
        change A * _ ≤ A * _
        rw [size_draw,size_draw,← h]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hB hr) (Item.first_pos _).le) hA₀.le
    · exact (hfree h).mono hs (region_shell hA₀ hB hP k)

/-- The kinds of the items of a family. -/
def kinds (w : Family) : Fin w.1 → ℕ := fun i => (w.2 i).marks

/-- The diagram of a legal family. -/
def graph (hA : 1 ≤ A) (hB : 1 ≤ B) (hAB : A^2 < B) (w : {w : Family // Legal A B w.2}) :
    Diagram.Graph A B :=
  ⟨form (kinds w.val),draw (kinds w.val) w.val.2,valid_draw hA hB hAB (fun _ => rfl) w.property⟩

theorem measurable_draw (P : Fin n → ℕ) : Measurable (draw P) :=
  (measurable_pi_iff.mpr fun i => Item.measurable_pin.comp
      (measurable_pi_apply (pick (single P) i))).prodMk
    (measurable_pi_iff.mpr fun i => Item.measurable_seat.comp
      (measurable_pi_apply (pick (chained P) i)))

/-- A Borel function of diagrams is a Borel function of legal families. -/
theorem measurable_drawn (hA : 1 < A) (hB : 1 ≤ B) (hAB : A^2 < B)
    {F : (s : Shape) → Data s → ℝ} (hF : ∀ s, Measurable fun x : Drawing A B s => F s x.val) :
    Measurable fun w : {w : Family // Legal A B w.2} =>
      F (form (kinds w.val)) (draw (kinds w.val) w.val.2) := by
  let g (s : Shape) : Data s → ℝ := Function.extend Subtype.val (fun x : Drawing A B s => F s x.val) 0
  have hg (s : Shape) : Measurable (g s) :=
    (MeasurableEmbedding.subtypeVal (Diagram.measurableSet_valid hA
      (zero_lt_one.trans_le hB))).measurable_extend (hF s) measurable_const
  have hn (n : ℕ) : Measurable fun x : Fin n → Item =>
      g (form fun i => (x i).marks) (draw (fun i => (x i).marks) x) := by
    have h₁ : Measurable fun q : (Fin n → ℕ) × (Fin n → Item) => g (form q.1) (draw q.1 q.2) :=
      measurable_from_prod_countable_right fun P => (hg (form P)).comp (measurable_draw P)
    exact h₁.comp ((measurable_pi_iff.mpr fun i =>
      Item.measurable_marks.comp (measurable_pi_apply i)).prodMk measurable_id)
  have hm : Measurable fun w : Family => g (form (kinds w)) (draw (kinds w) w.2) :=
    measurable_family hn
  have he : (fun w : {w : Family // Legal A B w.2} => F (form (kinds w.val)) (draw (kinds w.val) w.val.2)) =
      fun w => g (form (kinds w.val)) (draw (kinds w.val) w.val.2) := funext fun w =>
    (Subtype.val_injective.extend_apply (fun x : Drawing A B (form (kinds w.val)) => F _ x.val) 0
      (graph hA.le hB hAB w).2).symm
  rw [he]
  exact hm.comp measurable_subtypeVal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
