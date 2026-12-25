module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Prediction
import Mathlib.Tactic

/-! The weight of the closed root paths which meet an observed set is at most the tensor
read in the direction of the predicted spin, plateau/hit.md, (3). The direction is
regularized, so all readings are continuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Finset

variable {n : ℕ} {G : Fin n → Fin n → ℝ} {M e : Fin n → ℝ} {r ε : ℝ}

/-- The part without trace. -/
def bare (G : Fin n → Fin n → ℝ) (a b : Fin n) : ℝ := G a b - if a = b then (n:ℝ)⁻¹ else 0

/-- The quadratic form of a table. -/
def form (G : Fin n → Fin n → ℝ) (u : Fin n → ℝ) : ℝ := ∑ a, ∑ b, u a * u b * G a b

/-- The size of a table. -/
def size (G : Fin n → Fin n → ℝ) : ℝ := √(∑ a, ∑ b, G a b ^ 2)

theorem form_le (G : Fin n → Fin n → ℝ) (u : Fin n → ℝ) : form G u ≤ (∑ a, u a ^ 2) * size G := by
  have h := sum_mul_sq_le_sq_mul_sq (univ ×ˢ univ : Finset (Fin n × Fin n))
    (fun p => u p.1 * u p.2) fun p => G p.1 p.2
  simp only [sum_product, mul_pow] at h
  have h2 : form G u ^ 2 ≤ (∑ a, u a ^ 2) ^ 2 * ∑ a, ∑ b, G a b ^ 2 := by
    refine h.trans_eq (congrArg (· * _) ?_)
    rw [sq, sum_mul_sum]
  calc form G u ≤ |form G u| := le_abs_self _
    _ ≤ √((∑ a, u a ^ 2) ^ 2 * ∑ a, ∑ b, G a b ^ 2) := Real.abs_le_sqrt h2
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sum_nonneg fun a _ => sq_nonneg _), size]

theorem form_bare (G : Fin n → Fin n → ℝ) (u : Fin n → ℝ) :
    form (bare G) u = form G u - (n:ℝ)⁻¹ * ∑ a, u a ^ 2 := by
  simp only [form, bare, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [mul_sum]
  exact congrArg _ (sum_congr rfl fun a _ => by ring)

/-- The trace off a direction. -/
theorem trace_off (hs : ∀ a b, G a b = G b a) (he : ∑ a, e a ^ 2 = 1) :
    ∑ k, form G (fun a => (if a = k then 1 else 0) - e k * e a) = ∑ a, G a a - form G e := by
  have h1 (k : Fin n) : form G (fun a => (if a = k then 1 else 0) - e k * e a) =
      G k k - 2 * (e k * ∑ b, e b * G k b) + e k ^ 2 * form G e := by
    have h2 (a b : Fin n) : ((if a = k then 1 else 0) - e k * e a) *
        ((if b = k then 1 else 0) - e k * e b) * G a b =
        (if a = k then (if b = k then G a b else 0) else 0) - (if a = k then e k * (e b * G a b) else 0) -
          (if b = k then e k * (e a * G a b) else 0) + e k ^ 2 * (e a * e b * G a b) := by
      split_ifs <;> ring
    simp only [form, h2, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum]
    have h3 : ∑ a, ∑ b, (if a = k then (if b = k then G a b else 0) else 0) = G k k := by
      rw [sum_eq_single k (fun a _ ha => by simp [ha]) (by simp)]
      simp
    have h4 : ∑ a, ∑ b, (if a = k then e k * (e b * G a b) else 0) = e k * ∑ b, e b * G k b := by
      rw [sum_eq_single k (fun a _ ha => by simp [ha]) (by simp), mul_sum]
      simp
    have h5 : ∑ a, e k * (e a * G a k) = e k * ∑ b, e b * G k b := by
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by rw [hs a k]
    rw [h3, h4]
    rw [← mul_sum] at h5
    rw [h5]
    ring
  simp only [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, he, one_mul]
  have h6 : ∑ k, e k * ∑ b, e b * G k b = form G e := by
    simp only [form, mul_sum, mul_assoc]
  rw [h6]
  ring

/-- If the second moments off the direction `e` are at most `r`, then `1 - n * r` is at most
the tensor in this direction. -/
theorem direction_le (hs : ∀ a b, G a b = G b a) (ht : ∑ a, G a a = 1) (he : ∑ a, e a ^ 2 = 1)
    (hr : ∀ u : Fin n → ℝ, ∑ a, u a * e a = 0 → form G u ≤ (∑ a, u a ^ 2) * r) :
    (n - 1) * (1 - n * r) ≤ n * form (bare G) e := by
  have hn : (n:ℝ) ≠ 0 := by
    rintro h0
    obtain rfl : n = 0 := by exact_mod_cast h0
    simp at he
  have h1 := trace_off hs he
  have h2 : ∑ k, form G (fun a => (if a = k then 1 else 0) - e k * e a) ≤ (n - 1) * r := by
    have hu (k : Fin n) : ∑ a, ((if a = k then 1 else 0) - e k * e a) ^ 2 = 1 - e k ^ 2 := by
      have (a : Fin n) : ((if a = k then 1 else 0) - e k * e a) ^ 2 =
          (if a = k then 1 - 2 * (e k * e a) else 0) + e k ^ 2 * e a ^ 2 := by
        split_ifs <;> ring
      simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum, he]
      ring
    refine (sum_le_sum fun k _ => hr _ ?_).trans_eq ?_
    · simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
        mul_assoc, ← mul_sum, ← sq, he]
      ring
    · simp only [hu, ← sum_mul, sum_sub_distrib, he]
      simp
  rw [h1, ht] at h2
  have h3 : (n:ℝ) * (form G e - (n:ℝ)⁻¹) = n * form G e - 1 := by rw [mul_sub, mul_inv_cancel₀ hn]
  rw [form_bare, he, mul_one, h3]
  nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]

/-- The same with a vector of any length and a regularization. -/
theorem direction_reg_le (hn : 0 < n) (hs : ∀ a b, G a b = G b a) (ht : ∑ a, G a a = 1) (hε : 0 < ε)
    (hr : ∀ u : Fin n → ℝ, ∑ a, u a * M a = 0 → form G u ≤ (∑ a, u a ^ 2) * r) :
    (n - 1) * (1 - n * r) ≤ n * (form (bare G) M / (∑ a, M a ^ 2 + ε) +
      ε / (∑ a, M a ^ 2 + ε) * size (bare G)) := by
  set q := ∑ a, M a ^ 2 with hq
  have hq0 : 0 ≤ q := sum_nonneg fun a _ => sq_nonneg _
  rcases hq0.eq_or_lt with h0 | hp
  · have hM (a : Fin n) : M a = 0 := by
      have := (sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg (M a)).mp h0.symm a (mem_univ a)
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    let k : Fin n := ⟨0, hn⟩
    have h1 := direction_le (e := fun a => if a = k then 1 else 0) hs ht (by simp)
      fun u _ => hr u (by simp [hM])
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
    have h2 := form_le (bare G) fun a => if a = k then 1 else 0
    have h3 : form (bare G) M = 0 := by simp [form, hM]
    rw [h3, ← h0, zero_add, zero_div, zero_add, div_self hε.ne', one_mul]
    simpa using h2
  · have hsq := Real.sqrt_pos.mpr hp
    have hss := Real.mul_self_sqrt hp.le
    let e (a : Fin n) : ℝ := M a / √q
    have he : ∑ a, e a ^ 2 = 1 := by
      simp only [e, div_pow, ← sum_div, Real.sq_sqrt hp.le]
      exact div_self hp.ne'
    have h1 := direction_le (e := e) hs ht he fun u hu => hr u (by
      have : ∑ a, u a * e a = (∑ a, u a * M a) / √q := by
        rw [sum_div]
        exact sum_congr rfl fun a _ => (mul_div_assoc _ _ _).symm
      rw [this, div_eq_zero_iff] at hu
      exact hu.resolve_right hsq.ne')
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
    have h2 : form (bare G) M = q * form (bare G) e := by
      rw [form, form, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      simp only [e]
      field_simp
      rw [Real.sq_sqrt hp.le]
    have h3 := form_le (bare G) e
    rw [he, one_mul] at h3
    rw [h2, div_mul_eq_mul_div, ← add_div, le_div_iff₀ (by positivity)]
    nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
