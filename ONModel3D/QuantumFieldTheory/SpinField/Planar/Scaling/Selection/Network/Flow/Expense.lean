module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Item
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The size of a family of items. New items cost their number and the
logarithm of the ratio of scales, and the two sides of a sphere share the
size of the family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Volume
open QFTInfra.Foundation (Point radius)

variable {A B : ℝ} {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ι → Item} {y : κ → Item}

/-- The largest scale or distance of a family. -/
def breadth (B : ℝ) (x : ι → Item) : ℝ :=
  Volume.diameter (fun i => (x i).center) fun i => (x i).last B

/-- The gap integral of a family. -/
def gaps (x : ι → Item) (D : ℝ) : ℝ := omega (fun i => (x i).center) (fun i => (x i).first) D

def count (x : ι → Item) : ℕ := ∑ i, (x i).marks

/-- The complete size of a family. The gap integral is measured in units of one long period. -/
def expense (B : ℝ) (x : ι → Item) : ℝ :=
  1 + Fintype.card ι + count x + gapRate B * gaps x (breadth B x)

theorem breadth_nonneg (B : ℝ) (x : ι → Item) : 0 ≤ breadth B x := Volume.diameter_nonneg _ _

theorem last_le_breadth (B : ℝ) (x : ι → Item) (i : ι) : (x i).last B ≤ breadth B x :=
  Volume.size_le (fun i => (x i).center) (fun i => (x i).last B) i

theorem distance_le_breadth (B : ℝ) (x : ι → Item) (i j : ι) :
    radius ((x i).center - (x j).center) ≤ breadth B x :=
  Volume.distance_le (fun i => (x i).center) (fun i => (x i).last B) i j

omit [Fintype ι] in
theorem breadth_le {D : ℝ} (hD : 0 ≤ D) (h₁ : ∀ i, (x i).last B ≤ D)
    (h₂ : ∀ i j, radius ((x i).center - (x j).center) ≤ D) : breadth B x ≤ D :=
  Volume.diameter_le _ _ hD h₁ h₂

theorem breadth_pos [Nonempty ι] (hB : 1 ≤ B) (x : ι → Item) : 0 < breadth B x :=
  ((x (Classical.arbitrary ι)).last_pos hB).trans_le (last_le_breadth B x _)

omit [Fintype κ] in
theorem breadth_comp (f : κ → ι) : breadth B (x ∘ f) ≤ breadth B x :=
  breadth_le (breadth_nonneg B x) (fun _ => last_le_breadth B x _)
    fun _ _ => distance_le_breadth B x _ _

theorem expense_nonneg (B : ℝ) (x : ι → Item) : 1 ≤ expense B x := by
  have := Volume.nonneg (fun i => (x i).center) (fun i => (x i).first) (breadth B x)
  have h : (0:ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h' : (0:ℝ) ≤ count x := Nat.cast_nonneg _
  unfold expense gaps
  linarith only [mul_nonneg (gapRate_pos B).le this,h,h']

/-- A part of a family costs less. -/
theorem expense_comp {f : κ → ι} (hf : Function.Injective f) :
    expense B (x ∘ f) ≤ expense B x := by
  classical
  have h₁ : (Fintype.card κ : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_le_of_injective f hf
  have h₂ : (count (x ∘ f) : ℝ) ≤ count x := by
    refine Nat.cast_le.mpr ?_
    calc
      count (x ∘ f) = ∑ i ∈ Finset.univ.image f, (x i).marks :=
        (Finset.sum_image (f := fun i => (x i).marks) fun a _ b _ h => hf h).symm
      _ ≤ count x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h₃ : gaps (x ∘ f) (breadth B (x ∘ f)) ≤ gaps x (breadth B x) := by
    have h₄ := omega_mono (z := fun k => (x (f k)).center) (s := fun k => (x (f k)).first)
      (fun k => (x (f k)).first_pos) (breadth_comp (B := B) (x := x) f)
    have h₅ := omega_comp (z := fun i => (x i).center) (s := fun i => (x i).first)
      (fun i => (x i).first_pos) f (breadth B x)
    exact h₄.trans h₅
  unfold expense
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (gapRate_pos B).le]

theorem expense_equiv (e : κ ≃ ι) : expense B (x ∘ e) = expense B x := by
  refine (expense_comp e.injective).antisymm ?_
  have h := expense_comp (B := B) (x := x ∘ e) e.symm.injective
  rwa [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at h

/-- Add items at a bounded distance of an old one. -/
theorem expense_append (hB : 1 ≤ B) (i : ι) {δ σ D : ℝ}
    (hd : ∀ k, radius ((y k).center - (x i).center) ≤ δ) (hs : (x i).first ≤ δ) (hσ : 0 < σ)
    (hσ' : ∀ k, σ ≤ (y k).first) (hσδ : σ ≤ δ) (hD : breadth B x ≤ D) (hδ : δ ≤ D)
    (hy : breadth B (Sum.elim x y) ≤ D) :
    expense B (Sum.elim x y) ≤ expense B x + (Fintype.card κ + count y +
      Fintype.card κ * (unitVolume * (Real.log (δ/σ) + 3)) +
        8*unitVolume*Real.log (D/breadth B x)) := by
  have hne : Nonempty ι := ⟨i⟩
  have h₀ := breadth_pos hB x
  have h₁ : gaps (Sum.elim x y) (breadth B (Sum.elim x y)) ≤ gaps (Sum.elim x y) D :=
    omega_mono (fun j => Item.first_pos _) hy
  have h₂ : gaps (Sum.elim x y) D ≤ gaps x D +
      Fintype.card κ * (unitVolume * (Real.log (δ/σ) + 3)) := by
    have h := omega_append (z := fun i => (x i).center) (s := fun i => (x i).first)
      (z' := fun k => (y k).center) (s' := fun k => (y k).first) (fun i => (x i).first_pos)
      i hd hs hσ hσ' hσδ hδ
    have hz : (fun j => (Sum.elim x y j).center) =
        Sum.elim (fun i => (x i).center) fun k => (y k).center := by
      funext j; cases j <;> rfl
    have hs : (fun j => (Sum.elim x y j).first) =
        Sum.elim (fun i => (x i).first) fun k => (y k).first := by
      funext j; cases j <;> rfl
    unfold gaps
    rw [hz,hs]
    exact h
  have h₃ : gaps x D ≤ gaps x (breadth B x) + 8*unitVolume*Real.log (D/breadth B x) :=
    omega_beyond (fun i => (x i).first_pos) (distance_le_breadth B x) h₀ hD
  have h₄ : (Fintype.card (ι ⊕ κ) : ℝ) = Fintype.card ι + Fintype.card κ := by
    rw [Fintype.card_sum]
    push_cast
    rfl
  have h₅ : (count (Sum.elim x y) : ℝ) = count x + count y := by
    unfold count
    rw [Fintype.sum_sum_type]
    push_cast
    rfl
  unfold expense
  rw [h₄,h₅]
  have h₆ := gapRate_add B (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg unitVolume_pos.le
    (add_nonneg (Real.log_nonneg ((one_le_div hσ).mpr hσδ)) (by norm_num)))) h₂
  have h₇ := gapRate_add B (mul_nonneg (mul_nonneg (by norm_num) unitVolume_pos.le)
    (Real.log_nonneg ((one_le_div h₀).mpr hD))) h₃
  linarith only [mul_le_mul_of_nonneg_left h₁ (gapRate_pos B).le,h₆,h₇]

/-- The two sides of a sphere share the cost of a family. -/
theorem expense_split {c : Point 2} {R D₁ : ℝ} (hR : 0 < R)
    (hin : ∀ i, radius ((x i).center - c) ≤ R/4)
    (hout : ∀ k, (y k).first ≤ R → 4*R ≤ radius ((y k).center - c))
    (hD : R ≤ breadth B (Sum.elim x y)) (hD₁ : R ≤ D₁) (hx : breadth B x ≤ D₁) :
    expense B x + expense B y ≤ expense B (Sum.elim x y) + (1 + 8*unitVolume*Real.log (D₁/R)) := by
  have h₁ := omega_split (z := fun i => (x i).center) (s := fun i => (x i).first)
    (z' := fun k => (y k).center) (s' := fun k => (y k).first) (fun i => (x i).first_pos)
    (fun k => (y k).first_pos) hR hin hout hD hD₁
  have hz : (fun j => (Sum.elim x y j).center) =
      Sum.elim (fun i => (x i).center) fun k => (y k).center := by
    funext j; cases j <;> rfl
  have hs : (fun j => (Sum.elim x y j).first) =
      Sum.elim (fun i => (x i).first) fun k => (y k).first := by
    funext j; cases j <;> rfl
  have h₂ : gaps x (breadth B x) ≤ gaps x D₁ := omega_mono (fun i => (x i).first_pos) hx
  have h₃ : gaps y (breadth B y) ≤ gaps y (breadth B (Sum.elim x y)) :=
    omega_mono (fun k => (y k).first_pos) (breadth_comp (x := Sum.elim x y) Sum.inr)
  have h₄ : (Fintype.card (ι ⊕ κ) : ℝ) = Fintype.card ι + Fintype.card κ := by
    rw [Fintype.card_sum]
    push_cast
    rfl
  have h₅ : (count (Sum.elim x y) : ℝ) = count x + count y := by
    unfold count
    rw [Fintype.sum_sum_type]
    push_cast
    rfl
  unfold expense
  rw [h₄,h₅]
  unfold gaps at h₂ h₃ ⊢
  rw [hz,hs]
  have h₆ := gapRate_split B (mul_nonneg (mul_nonneg (by norm_num) unitVolume_pos.le)
    (Real.log_nonneg ((one_le_div hR).mpr hD₁))) h₁
  linarith only [h₆,mul_le_mul_of_nonneg_left h₂ (gapRate_pos B).le,
    mul_le_mul_of_nonneg_left h₃ (gapRate_pos B).le]

theorem measurable_breadth (B : ℝ) : Measurable (breadth B : (ι → Item) → ℝ) :=
  Volume.measurable_diameter
    (measurable_pi_iff.mpr fun i => Item.measurable_center.comp (measurable_pi_apply i))
    (measurable_pi_iff.mpr fun i => (Item.measurable_last B).comp (measurable_pi_apply i))

theorem measurable_count : Measurable (count : (ι → Item) → ℕ) :=
  Finset.measurable_sum _ fun i _ => Item.measurable_marks.comp (measurable_pi_apply i)

theorem measurable_expense (B : ℝ) : Measurable (expense B : (ι → Item) → ℝ) := by
  refine (measurable_const.add ((measurable_from_nat (f := fun n : ℕ => (n:ℝ))).comp
    measurable_count)).add ?_
  exact measurable_const.mul (Volume.measurable
    (measurable_pi_iff.mpr fun i => Item.measurable_center.comp (measurable_pi_apply i))
    (measurable_pi_iff.mpr fun i => Item.measurable_first.comp (measurable_pi_apply i))
    (measurable_breadth B))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
