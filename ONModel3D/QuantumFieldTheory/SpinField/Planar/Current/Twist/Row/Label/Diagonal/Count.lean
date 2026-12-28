module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Local

/-! Selecting many ordinary partners. A large sum over ordered pairs
is reduced to a positive proportion of first legs before trimming any
large exterior responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge
open Scaling.Thermal.Length.Arrival (four four_nonneg)

def loss (K : ℝ) : ℝ := 8 * K^4

def cap (K : ℝ) : ℝ := 4 * K * loss K

variable {K n g b A : ℝ} {α : Type}

theorem loss_lower (h : 1 ≤ K) : 8 ≤ loss K := by
  have hh := pow_le_pow_left₀ zero_le_one h 4
  rw [one_pow] at hh
  exact (mul_one (8:ℝ)).symm.le.trans (mul_le_mul_of_nonneg_left hh (by norm_num))

theorem loss_pos (h : 1 ≤ K) : 0 < loss K :=
  lt_of_lt_of_le (by norm_num) (loss_lower h)

theorem cap_lower (h : 1 ≤ K) : K ≤ cap K := by
  have hk := zero_lt_one.trans_le h
  unfold cap
  exact (by linarith only [hk] : K ≤ 4*K).trans
    (le_mul_of_one_le_right (by positivity) (by linarith only [loss_lower h]))

theorem cap_pos (h : 1 ≤ K) : 0 < cap K :=
  (zero_lt_one.trans_le h).trans_le (cap_lower h)

/-- Discard at most one part in `loss K` of the *original* volume
on every invocation, including when trimming a smaller subset. -/
theorem trim (V : Finset α) (f : α → ℝ) (hk : 1 ≤ K) (ht : 0 < A)
    (hf : ∀ a ∈ V, 0 ≤ f a) (hs : (∑ a ∈ V, f a) ≤ 4 * K * n * A) :
    loss K * V.card ≤ loss K * (V.filter fun a => f a ≤ cap K * A).card + n := by
  have hp := cap_pos hk
  have q (a : α) (ha : a ∈ V) :
      cap K * A ≤ (if f a ≤ cap K * A then cap K * A else 0) + f a := by
    split
    · exact le_add_of_nonneg_right (hf a ha)
    · next h => exact (not_le.mp h).le.trans_eq (zero_add _).symm
  have h := Finset.sum_le_sum q
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (mul_pos hp ht)
  have hu := mul_le_mul_of_nonneg_left (h.trans (add_le_add_right hs _)) (loss_pos hk).le
  unfold cap at *
  linarith only [hu]

private theorem many_arith {r v : ℝ} (hk : 1 ≤ K) (hn : 0 < n) (hg : 0 < g)
    (hb : 0 < b) (hr : 0 ≤ r) (hv : 0 ≤ v) (h : v ≤ K * n)
    (ht : loss K * (n^2 * g * b) ≤
      K * (K * g * b * (2 * v * (v + r * loss K)))) :
    3 * n ≤ loss K * r := by
  have hp := zero_lt_one.trans_le hk
  have hl := loss_pos hk
  have hu := ht.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left h zero_le_two) (add_le_add_left h _)
      (by positivity) (by positivity)) (by positivity)) hp.le)
  refine (show 3 * n ≤ 3 * K * n by
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 3)) hn.le).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < 2 * K^3 * n * g * b by positivity)
  unfold loss at *
  linarith only [hu]

theorem many (V : Finset α) (H : α → α → ℝ) (f : α → ℝ)
    (hk : 1 ≤ K) (hn : 0 < n) (hg : 0 < g) (hb : 0 < b) (hA : 0 < A)
    (hv : (V.card:ℝ) ≤ K * n)
    (hu : ∀ u ∈ V, ∀ v ∈ V, H u v ≤ K * g * b)
    (hl : n^2 * g * b ≤ K * ∑ u ∈ V, ∑ v ∈ V, H u v)
    (ht : ∀ u ∈ V, ∀ v ∈ V, H u v * A ≤ (f u + f v) * (K * g)) :
    3 * n ≤ loss K * (V.filter fun u => b * A ≤ loss K * f u).card := by
  have hp := zero_lt_one.trans_le hk
  have hd := loss_pos hk
  let w (u : α) := 1 + if b * A ≤ loss K * f u then loss K else 0
  have hw (u : α) : 1 ≤ w u := by
    unfold w
    split <;> linarith only [hd]
  have hs (u : α) (hu' : u ∈ V) (v : α) (hv' : v ∈ V) :
      loss K * H u v ≤ K * g * b * (w u + w v) := by
    by_cases hh : loss K ≤ w u + w v
    · rw [mul_comm (loss K)]
      exact mul_le_mul (hu u hu' v hv') hh hd.le (by positivity)
    have h₁ : ¬ b * A ≤ loss K * f u := by
      intro h
      have : w u = 1 + loss K := by simp only [w, ite_eq_left h]
      exact hh (by linarith only [this, hw v])
    have h₂ : ¬ b * A ≤ loss K * f v := by
      intro h
      have : w v = 1 + loss K := by simp only [w, ite_eq_left h]
      exact hh (by linarith only [this, hw u])
    have he := mul_le_mul_of_nonneg_right
      (show loss K * (f u + f v) ≤ b * A * (w u + w v) by
        linarith only [not_le.mp h₁, not_le.mp h₂,
          mul_le_mul_of_nonneg_left (add_le_add (hw u) (hw v)) (mul_pos hb hA).le])
      (mul_pos hp hg).le
    apply le_of_mul_le_mul_right _ hA
    linarith only [he, mul_le_mul_of_nonneg_left (ht u hu' v hv') hd.le]
  have he : (∑ u ∈ V, w u) =
      V.card + ((V.filter fun u => b * A ≤ loss K * f u).card:ℝ) * loss K := by
    simp only [w, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  apply many_arith hk hn hg hb (Nat.cast_nonneg _) (Nat.cast_nonneg _) hv
  refine (mul_le_mul_of_nonneg_left hl hd.le).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hp.le
  simp only [Finset.mul_sum]
  refine (Finset.sum_le_sum fun u hu => Finset.sum_le_sum (hs u hu)).trans_eq ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
