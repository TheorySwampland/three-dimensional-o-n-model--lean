module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp

/-! # Finite squares for the mixed difference estimate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

open Finset

abbrev Node := ℕ × ℕ
abbrev Field := Node → ℝ

def square (z : Node) (l : ℕ) : Finset Node :=
  (range l ×ˢ range l).image (z + ·)

theorem mem_square {z w : Node} {l : ℕ} :
    w ∈ square z l ↔ z.1 ≤ w.1 ∧ w.1 < z.1 + l ∧ z.2 ≤ w.2 ∧ w.2 < z.2 + l := by
  constructor
  · rintro hw
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := mem_image.mp hw
    simp only [mem_product, mem_range] at hij
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  · intro hw
    refine mem_image.mpr ⟨(w.1-z.1, w.2-z.2), ?_, ?_⟩
    · simp only [mem_product, mem_range]
      omega
    · ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega

@[simp] theorem card_square (z : Node) (l : ℕ) : (square z l).card = l^2 := by
  rw [square, card_image_of_injective _ (add_right_injective z), card_product, card_range, sq]

theorem square_le {z w : Node} {l m : ℕ} (hx : z.1 ≤ w.1) (hy : z.2 ≤ w.2)
    (hu : w.1 + m ≤ z.1 + l) (hv : w.2 + m ≤ z.2 + l) :
    square w m ⊆ square z l := by
  intro v hv'
  rw [mem_square] at hv' ⊢
  omega

theorem square_mono (z : Node) {l m : ℕ} (h : l ≤ m) : square z l ⊆ square z m :=
  square_le le_rfl le_rfl (by omega) (by omega)

theorem sum_square (f : Field) (z : Node) (l : ℕ) :
    ∑ w ∈ square z l, f w = ∑ i ∈ range l, ∑ j ∈ range l, f (z+(i,j)) := by
  rw [square, sum_image (add_right_injective z).injOn, sum_product]

theorem sum_shift_le (f : Field) (hf : ∀ x, 0 ≤ f x) (z d : Node)
    {m l : ℕ} (hx : m + d.1 ≤ l) (hy : m + d.2 ≤ l) :
    ∑ w ∈ square z m, f (w+d) ≤ ∑ w ∈ square z l, f w := by
  rw [← sum_image (add_left_injective d).injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => hf w)
  intro w hw
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hw
  rw [mem_square] at hx' ⊢
  simp only [Prod.fst_add, Prod.snd_add]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
