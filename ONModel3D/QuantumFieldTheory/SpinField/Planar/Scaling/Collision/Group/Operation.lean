module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Follow
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Pairing

/-! Following a negative end preserves order and finite linear combinations.
Splitting the positive labels into two groups counts all possible endpoints,
including distinct occurrences at the same site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group

open MeasureTheory NonGaussian.Bridge Sector

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
    {q : I → ℝ} {F G : (I → ℕ) → (I → ℝ) → ℝ}

theorem follow_nonneg (hq : 0 ≤ q) (x : I) (a : I → ℕ)
    (h : ∀ i, 0 < a i → ∀ r, 0 ≤ r → r ≤ q → 0 ≤ F (a - Pi.single i 1) r) :
    0 ≤ follow g q x a F := by
  refine Finset.sum_nonneg fun i _ => ?_
  by_cases hi : a i = 0
  · simp [hi]
  exact mul_nonneg (Nat.cast_nonneg _) (integral_nonneg_of_ae
    ((Marked.law_bound g x i hq).mono fun _ ht => h i (Nat.pos_of_ne_zero hi) _ ht.1 ht.2))

theorem follow_mono (hq : 0 ≤ q) (x : I) (a : I → ℕ)
    (hF : ∀ a, Continuous (F a)) (hG : ∀ a, Continuous (G a))
    (h : ∀ i, 0 < a i → ∀ r, 0 ≤ r → r ≤ q →
      F (a - Pi.single i 1) r ≤ G (a - Pi.single i 1) r) :
    follow g q x a F ≤ follow g q x a G := by
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : a i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae
    (Chain.integrable_end g hq x i (hF _)) (Chain.integrable_end g hq x i (hG _))
    ((Marked.law_bound g x i hq).mono fun _ ht => h i (Nat.pos_of_ne_zero hi) _ ht.1 ht.2))
    (Nat.cast_nonneg _)

theorem follow_add (hq : 0 ≤ q) (x : I) (a : I → ℕ)
    (hF : ∀ a, Continuous (F a)) (hG : ∀ a, Continuous (G a)) :
    follow g q x a (fun a' r => F a' r + G a' r) =
      follow g q x a F + follow g q x a G := by
  rw [follow, follow, follow, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (Chain.integrable_end g hq x i (hF _))
    (Chain.integrable_end g hq x i (hG _)), mul_add]

theorem follow_const_mul (q : I → ℝ) (x : I) (a : I → ℕ) (c : ℝ)
    (F : (I → ℕ) → (I → ℝ) → ℝ) :
    follow g q x a (fun a' r => c * F a' r) = c * follow g q x a F := by
  rw [follow, follow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, mul_left_comm]

theorem follow_finsetSum {J : Type*} (hq : 0 ≤ q) (x : I) (a : I → ℕ)
    (s : Finset J) (F : J → (I → ℕ) → (I → ℝ) → ℝ)
    (hF : ∀ j ∈ s, ∀ a, Continuous (F j a)) :
    follow g q x a (fun a' r => ∑ j ∈ s, F j a' r) =
      ∑ j ∈ s, follow g q x a (F j) := by
  simp only [follow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j hj => Chain.integrable_end g hq x i (hF j hj _)),
    Finset.mul_sum]

theorem follow_residual (hq : 0 ≤ q) (x : I) (a b : I → ℕ) :
    follow g q x a (fun a' r => residual g r a' b) =
      residual g q a (b + Pi.single x 1) := by
  rw [residual_comm g q, Chain.extract g hq, follow]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [residual_comm g _ b (a - Pi.single i 1)]

theorem follow_pair (hq : 0 ≤ q) (x : I) (p n a b : I → ℕ) :
    follow g q x a (fun a' r => residual g r (p + a') (n + b)) +
      follow g q x p (fun p' r => residual g r (p' + a) (n + b)) =
      residual g q (p + a) (n + (b + Pi.single x 1)) := by
  rw [← add_assoc n b, ← follow_residual g hq, follow, follow, follow,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, Nat.cast_add, add_mul, add_comm ((p i : ℝ) * _)]
  congr 1
  · by_cases hi : a i = 0
    · simp [hi]
    have he : p + (a - Pi.single i 1) = p + a - Pi.single i 1 := by
      apply add_right_cancel (b := Pi.single i 1)
      rw [add_assoc, restore_single hi, restore_single (by simp [hi])]
    rw [he]
  · by_cases hi : p i = 0
    · simp [hi]
    have he : p - Pi.single i 1 + a = p + a - Pi.single i 1 := by
      apply add_right_cancel (b := Pi.single i 1)
      rw [add_right_comm, restore_single hi, restore_single (by simp [hi])]
    rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group
