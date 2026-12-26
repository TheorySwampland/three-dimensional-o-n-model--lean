module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Linear

/-! A crossing marks one label in each group. In either orientation
every label occurs once, in the marked pair or in the residual word.
This gives linearity in each slot, even for repeated tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word

open Removal

variable {ν : State} {p n a b s t : List Test} {u v : Test} {r q : ℝ}

private theorem left (ν : State) (s t n : List Test) (u v : Test) (r q : ℝ) :
    (value ν (s ++ (r • u + q • v) :: t) n).re =
      r * (value ν (s ++ u :: t) n).re + q * (value ν (s ++ v :: t) n).re := by
  rw [value_left, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

private theorem right (ν : State) (p s t : List Test) (u v : Test) (r q : ℝ) :
    (value ν p (s ++ (r • u + q • v) :: t)).re =
      r * (value ν p (s ++ u :: t)).re + q * (value ν p (s ++ v :: t)).re := by
  rw [value_right, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

private theorem loss_p :
    loss (value ν) (s ++ (r • u + q • v) :: t) n a b =
      r * loss (value ν) (s ++ u :: t) n a b + q * loss (value ν) (s ++ v :: t) n a b := by
  unfold loss
  apply mark_insert
  · intro m
    apply mark_combine
    intro j l
    have he := left ν [] [] [j] u v r q
    simp only [List.nil_append] at he
    rw [he, add_mul, mul_assoc, mul_assoc]
  · intro i x y
    apply mark_combine
    intro j l
    simp only [List.append_assoc, List.cons_append]
    rw [left, mul_add, mul_left_comm _ r, mul_left_comm _ q]

private theorem loss_n :
    loss (value ν) p (s ++ (r • u + q • v) :: t) a b =
      r * loss (value ν) p (s ++ u :: t) a b + q * loss (value ν) p (s ++ v :: t) a b := by
  unfold loss
  apply mark_combine
  intro i m
  apply mark_combine
  intro j l
  simp only [List.append_assoc, List.cons_append]
  rw [right, mul_add, mul_left_comm _ r, mul_left_comm _ q]

private theorem loss_a :
    loss (value ν) p n (s ++ (r • u + q • v) :: t) b =
      r * loss (value ν) p n (s ++ u :: t) b + q * loss (value ν) p n (s ++ v :: t) b := by
  unfold loss
  apply mark_combine
  intro i m
  apply mark_combine
  intro j l
  simp only [← List.append_assoc]
  rw [left, mul_add, mul_left_comm _ r, mul_left_comm _ q]

private theorem loss_b :
    loss (value ν) p n a (s ++ (r • u + q • v) :: t) =
      r * loss (value ν) p n a (s ++ u :: t) + q * loss (value ν) p n a (s ++ v :: t) := by
  unfold loss
  apply mark_combine
  intro i m
  apply mark_insert
  · intro l
    have he := right ν [i] [] [] u v r q
    simp only [List.nil_append] at he
    rw [he, add_mul, mul_assoc, mul_assoc]
  · intro j x y
    simp only [← List.append_assoc]
    rw [right, mul_add, mul_left_comm _ r, mul_left_comm _ q]

private theorem combine {F : Stable.Data Test} {p₁ n₁ a₁ b₁ p₂ n₂ a₂ b₂ : List Test}
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hu : Bound F p₁ n₁ a₁ b₁) (hv : Bound F p₂ n₂ a₂ b₂)
    (hi : (F (p ++ a) (n ++ b)).re =
      r * (F (p₁ ++ a₁) (n₁ ++ b₁)).re + q * (F (p₂ ++ a₂) (n₂ ++ b₂)).re)
    (hj : (F p n).re * (F a b).re =
      r * ((F p₁ n₁).re * (F a₁ b₁).re) + q * ((F p₂ n₂).re * (F a₂ b₂).re))
    (hk : loss F p n a b = r * loss F p₁ n₁ a₁ b₁ + q * loss F p₂ n₂ a₂ b₂)
    (hl : loss F p n b a = r * loss F p₁ n₁ b₁ a₁ + q * loss F p₂ n₂ b₂ a₂) :
    Bound F p n a b := by
  constructor
  · rw [hi, hj, hk]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu.upper hr)
      (mul_le_mul_of_nonneg_left hv.upper hq)).trans_eq (by ring)
  · rw [hi, hj, hl]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu.lower hr)
      (mul_le_mul_of_nonneg_left hv.lower hq)).trans_eq (by ring)

theorem Bound.mix_first_pos (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hu : Bound (value ν) (s ++ u :: t) n a b) (hv : Bound (value ν) (s ++ v :: t) n a b) :
    Bound (value ν) (s ++ (r • u + q • v) :: t) n a b := by
  refine combine hr hq hu hv ?_ ?_ loss_p loss_p
  · simp only [List.append_assoc, List.cons_append, left]
  · rw [left, add_mul, mul_assoc, mul_assoc]

theorem Bound.mix_first_neg (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hu : Bound (value ν) p (s ++ u :: t) a b) (hv : Bound (value ν) p (s ++ v :: t) a b) :
    Bound (value ν) p (s ++ (r • u + q • v) :: t) a b := by
  refine combine hr hq hu hv ?_ ?_ loss_n loss_n
  · simp only [List.append_assoc, List.cons_append, right]
  · rw [right, add_mul, mul_assoc, mul_assoc]

theorem Bound.mix_second_pos (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hu : Bound (value ν) p n (s ++ u :: t) b) (hv : Bound (value ν) p n (s ++ v :: t) b) :
    Bound (value ν) p n (s ++ (r • u + q • v) :: t) b := by
  refine combine hr hq hu hv ?_ ?_ loss_a loss_b
  · simp only [← List.append_assoc, left]
  · rw [left, mul_add, mul_left_comm _ r, mul_left_comm _ q]

theorem Bound.mix_second_neg (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hu : Bound (value ν) p n a (s ++ u :: t)) (hv : Bound (value ν) p n a (s ++ v :: t)) :
    Bound (value ν) p n a (s ++ (r • u + q • v) :: t) := by
  refine combine hr hq hu hv ?_ ?_ loss_b loss_a
  · simp only [← List.append_assoc, right]
  · rw [right, mul_add, mul_left_comm _ r, mul_left_comm _ q]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word
