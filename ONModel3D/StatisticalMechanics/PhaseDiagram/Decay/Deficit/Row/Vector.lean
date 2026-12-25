module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Bessel
import Mathlib.Algebra.Order.Chebyshev

/-! Square sums of finite real matrices and bounds of their operator norm in the
form of quadratic inequalities, the two norms used in slow/far.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row

open Matrix Finset
open Schatten (Bessel dotProduct_self_nonneg')

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]


theorem add_sq_sum_le {f g : I → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ i, f i ^ 2 ≤ a^2) (hg : ∑ i, g i ^ 2 ≤ b^2) :
    ∑ i, (f i + g i)^2 ≤ (a+b)^2 := by
  have h1 : ∑ i, f i * g i ≤ a * b := by
    refine le_of_sq_le_sq ?_ (mul_nonneg ha hb)
    refine (sum_mul_sq_le_sq_mul_sq univ f g).trans ?_
    rw [mul_pow]
    exact mul_le_mul hf hg (sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)
  have h2 : ∑ i, (f i + g i)^2 = ∑ i, f i ^ 2 + 2 * ∑ i, f i * g i + ∑ i, g i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h2]; nlinarith

theorem sum_sq_sum_le {S : Type} (s : Finset S) {f : S → I → ℝ} {a : S → ℝ} (ha : ∀ x ∈ s, 0 ≤ a x)
    (hf : ∀ x ∈ s, ∑ i, f x i ^ 2 ≤ a x ^ 2) :
    ∑ i, (∑ x ∈ s, f x i)^2 ≤ (∑ x ∈ s, a x)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp only [sum_insert hx]
    exact add_sq_sum_le (ha x (mem_insert_self _ _))
      (sum_nonneg fun y hy => ha y (mem_insert_of_mem hy)) (hf x (mem_insert_self _ _))
      (ih (fun y hy => ha y (mem_insert_of_mem hy)) fun y hy => hf y (mem_insert_of_mem hy))

theorem sq_sum_le_card {S : Type} (s : Finset S) (f : S → I → ℝ) :
    ∑ i, (∑ x ∈ s, f x i)^2 ≤ #s * ∑ x ∈ s, ∑ i, f x i ^ 2 := by
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun i _ => sq_sum_le_card_mul_sum_sq

theorem dot_self (x : I → ℝ) : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]

/-- The square of the operator norm is at most `B`. -/
def Op (G : Matrix I A ℝ) (B : ℝ) : Prop := ∀ c, ∑ i, (G *ᵥ c) i ^ 2 ≤ B * ∑ a, c a ^ 2

/-- The sum of the squares of the entries. -/
def total (G : Matrix I A ℝ) : ℝ := ∑ i, ∑ a, G i a ^ 2

theorem total_nonneg (G : Matrix I A ℝ) : 0 ≤ total G :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem total_transpose (G : Matrix I A ℝ) : total Gᵀ = total G := sum_comm

theorem total_eq_sum (G : Matrix I A ℝ) : total G = ∑ p : I × A, G p.1 p.2 ^ 2 := by
  rw [Fintype.sum_prod_type]; rfl

theorem Op.mono {G : Matrix I A ℝ} {B B' : ℝ} (h : Op G B) (hB : B ≤ B') : Op G B' :=
  fun c => (h c).trans (mul_le_mul_of_nonneg_right hB (sum_nonneg fun _ _ => sq_nonneg _))

theorem Op.transpose {G : Matrix I A ℝ} {B : ℝ} (hB : 0 ≤ B) (h : Op G B) : Op Gᵀ B := fun z => by
  set y := Gᵀ *ᵥ z
  have h1 : ∑ a, y a ^ 2 = ∑ i, z i * (G *ᵥ y) i := by
    rw [← dot_self, ← dotProduct, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
      transpose_transpose]
  have h2 := sum_mul_sq_le_sq_mul_sq univ z (G *ᵥ y)
  rw [← h1] at h2
  have h3 := h y
  have hz : 0 ≤ ∑ i, z i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hy : 0 ≤ ∑ a, y a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  obtain h0 | h0 := hy.eq_or_lt
  · rw [← h0]; exact mul_nonneg hB hz
  · nlinarith [mul_le_mul_of_nonneg_left h3 hz]

theorem total_mul_left {G : Matrix I A ℝ} {B : ℝ} (h : Op G B) (X : Matrix A J ℝ) :
    total (G * X) ≤ B * total X := by
  rw [← total_transpose, ← total_transpose X, total, total, mul_sum]
  exact sum_le_sum fun j _ => h fun a => X a j

theorem total_mul_right {G : Matrix J A ℝ} {B : ℝ} (h : Op Gᵀ B) (X : Matrix I J ℝ) :
    total (X * G) ≤ B * total X := by
  rw [← total_transpose, transpose_mul, ← total_transpose X]
  exact total_mul_left h _

theorem Op.mul {G : Matrix I A ℝ} {X : Matrix A J ℝ} {B B' : ℝ} (hB : 0 ≤ B) (h : Op G B)
    (h' : Op X B') : Op (G * X) (B * B') := fun c => by
  rw [← mulVec_mulVec, mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (h' c) hB)

/-- A matrix with the rows of a Bessel system. -/
theorem op_of_bessel {u : I → A → ℝ} (h : Bessel u) : Op (Matrix.of u) 1 := fun c => by
  rw [one_mul, ← dot_self c]
  exact h c

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row
end
