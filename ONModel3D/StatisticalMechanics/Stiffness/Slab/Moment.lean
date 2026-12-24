module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Flux
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The second moment of the distance under the response to one end. Up to the
distance `1/h` it is summed from the flux, and further away the field makes
the flux decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open LeeYang

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}
  {ℓ : I → ℕ} {n : ℕ} {β A h : ℝ} {q : I → ℝ}


/-- The constant of the second moment. -/
def momentBound (β : ℝ) : ℝ := 128 * β^3 + 32 * β^2 + 64 * β

/-- Distances up to `K` are read from the layers up to `K`. -/
theorem square_le (r K : ℕ) (hr : 1 ≤ r) :
    ((r:ℝ) + 1)^2 ≤ 8 * ((r - K : ℕ) : ℝ)^2 +
      16 * ∑ k ∈ Finset.Icc 1 K, (if k ≤ r then (k:ℝ) else 0) := by
  have h1 : ∑ k ∈ Finset.Icc 1 K, (if k ≤ r then (k:ℝ) else 0) = ∑ k ∈ Finset.range (min r K + 1), (k:ℝ) := by
    rw [← Finset.sum_filter]
    have h2 : (Finset.range (min r K + 1)) = insert 0 ((Finset.Icc 1 K).filter fun k => k ≤ r) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [h2, Finset.sum_insert (by simp), Nat.cast_zero, zero_add]
  have h3 : (∑ k ∈ Finset.range (min r K + 1), (k:ℝ)) * 2 = (min r K : ℕ) * ((min r K : ℕ) + 1) := by
    have h := Finset.sum_range_id_mul_two (min r K + 1)
    rw [Nat.add_sub_cancel] at h
    have h' : ((∑ k ∈ Finset.range (min r K + 1), k : ℕ) : ℝ) * 2 =
        ((min r K + 1 : ℕ) : ℝ) * ((min r K : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sum] at h'
    rw [h']
    push_cast
    ring
  have h4 : (r:ℝ) = ((r - K : ℕ) : ℝ) + ((min r K : ℕ) : ℝ) := by
    exact_mod_cast (by omega : r = (r - K) + min r K)
  have h5 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h6 : (0:ℝ) ≤ ((min r K : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [h1]
  nlinarith only [h3, h4, h5, h6, sq_nonneg (((r - K : ℕ) : ℝ) - ((min r K : ℕ) : ℝ))]

theorem second_moment (h2 : 2 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j) (hL : Layered u v J ℓ n β A)
    (hh : 0 < h) (hh1 : h ≤ 1) (hq : ∀ x, h ≤ q x) :
    ∑ x, ((ℓ x : ℝ) + 1)^2 * (q x * response i j u v J ℓ β q x) ≤ momentBound β * A / h := by
  let U := response i j u v J ℓ β q
  let K := ⌈1 / h⌉₊
  have hU := response_nonneg (q := q) hij hL
  have hs := edgeField_nonneg (ℓ := ℓ) hL.strength
  have hq0 (x : I) : 0 ≤ q x := hh.le.trans (hq x)
  have hβ := hL.strength
  have hA := hL.area
  have hK1 : 1 ≤ K := Nat.one_le_ceil_iff.mpr (by positivity)
  have hKh : 1 ≤ K * h := by
    have h := Nat.le_ceil (1 / h)
    rwa [div_le_iff₀ hh] at h
  have hK2 : (K:ℝ) ≤ 2 / h := by
    have h3 := (Nat.ceil_lt_add_one (show 0 ≤ 1 / h by positivity)).le
    refine h3.trans ?_
    rw [div_add_one hh.ne']
    exact div_le_div_of_nonneg_right (by linarith only [hh1]) hh.le
  let a₀ := ∑ x, (if K ≤ ℓ x then 1 else 0) * U x
  let a₁ := ∑ x, ((ℓ x - K : ℕ) : ℝ) * U x
  let a₂ := ∑ x, ((ℓ x - K : ℕ) : ℝ)^2 * (q x * U x)
  have hB {k : ℕ} (hk : 1 ≤ k) := beyond_le (u := u) (v := v) (q := q) h2 h4 hij hL hq0 hk
  have h0 : a₀ ≤ 2 * (β * A) := by
    have h5 : h * a₀ ≤ beyond i j u v J ℓ β q K := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs
      · rw [one_mul]
        exact mul_le_mul_of_nonneg_right (hq x) (hU x)
      · simp
    have h6 : 0 ≤ a₀ := Finset.sum_nonneg fun x _ => mul_nonneg (by split_ifs <;> norm_num) (hU x)
    calc
      a₀ ≤ K * h * a₀ := le_mul_of_one_le_left h6 hKh
      _ = K * (h * a₀) := mul_assoc _ _ _
      _ ≤ K * beyond i j u v J ℓ β q K := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
      _ ≤ _ := hB hK1
  have h1 : h * a₁ ≤ 2 * β * a₀ := by
    have h5 := response_row (q := q) (f := fun r => ((r - K : ℕ) : ℝ))
      (F := fun r => if K ≤ r then 1 else 0) hij hL (fun r => Nat.cast_nonneg _)
      (by rw [Nat.sub_eq_zero_of_le hK1, Nat.cast_zero]) (fun r => by
        split_ifs with h
        · rw [show r + 1 - K = r - K + 1 by omega]
          simp
        · rw [show r + 1 - K = 0 by omega, show r - K = 0 by omega]
          simp) (fun r => by
        split_ifs with h
        · by_cases h' : K ≤ r
          · rw [show r + 1 - K = r - K + 1 by omega]
            simp
          · rw [show r + 1 - K = 0 by omega, show r - K = 0 by omega]
            simp
        · rw [show r + 1 - K = 0 by omega, show r - K = 0 by omega]
          simp)
    refine le_trans ?_ h5
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h6 : h ≤ edgeField ℓ β x + q x := (hq x).trans (le_add_of_nonneg_left (hs x))
    calc
      h * (((ℓ x - K : ℕ) : ℝ) * U x) = ((ℓ x - K : ℕ) : ℝ) * (h * U x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 (hU x)) (Nat.cast_nonneg _)
  have h2 : a₂ ≤ 2 * β * (2 * a₁ + a₀) := by
    have hd (r : ℕ) : |(((r + 1 - K : ℕ) : ℝ))^2 - ((r - K : ℕ) : ℝ)^2| =
        if K ≤ r then 2 * ((r - K : ℕ) : ℝ) + 1 else 0 := by
      split_ifs with h
      · rw [show r + 1 - K = r - K + 1 by omega]
        push_cast
        rw [abs_of_nonneg]
        · ring
        · nlinarith only [show (0:ℝ) ≤ ((r - K : ℕ) : ℝ) from Nat.cast_nonneg _]
      · rw [show r + 1 - K = 0 by omega, show r - K = 0 by omega]
        simp
    have h5 := response_row (q := q) (f := fun r => ((r - K : ℕ) : ℝ)^2)
      (F := fun r => if K ≤ r then 2 * ((r - K : ℕ) : ℝ) + 1 else 0) hij hL (fun r => sq_nonneg _)
      (by rw [Nat.sub_eq_zero_of_le hK1, Nat.cast_zero, zero_pow two_ne_zero])
      (fun r => (hd r).le) (fun r => by
        rw [hd]
        by_cases h : K ≤ r
        · rw [ite_eq_left h, ite_eq_left (by omega)]
          have : ((r - K : ℕ) : ℝ) ≤ ((r + 1 - K : ℕ) : ℝ) := by exact_mod_cast (by omega : r - K ≤ r + 1 - K)
          linarith only [this]
        · rw [ite_eq_right h]
          split_ifs
          · positivity
          · exact le_rfl)
    refine le_trans (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hs x)) (hU x)) (sq_nonneg _))
        (h5.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    change _ ≤ 2 * (((ℓ x - K : ℕ) : ℝ) * U x) + (if K ≤ ℓ x then 1 else 0) * U x
    split_ifs
    · exact le_of_eq (by ring)
    · rw [zero_mul, add_zero]
      exact mul_nonneg zero_le_two (mul_nonneg (Nat.cast_nonneg _) (hU x))
  have h3 : ∑ x, ((ℓ x : ℝ) + 1)^2 * (q x * U x) ≤ 8 * a₂ +
      16 * ∑ k ∈ Finset.Icc 1 K, (k:ℝ) * beyond i j u v J ℓ β q k := by
    have h5 (x : I) := mul_le_mul_of_nonneg_right (square_le (ℓ x) K (hL.range x).1)
      (mul_nonneg (hq0 x) (hU x))
    refine (Finset.sum_le_sum fun x _ => h5 x).trans_eq ?_
    simp only [add_mul, Finset.sum_add_distrib, a₂, beyond, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.Icc 1 K)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => by ring)
      (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_)
    split_ifs
    · ring
    · simp
  have h5 : ∑ k ∈ Finset.Icc 1 K, (k:ℝ) * beyond i j u v J ℓ β q k ≤ K * (2 * (β * A)) := by
    refine (Finset.sum_le_sum fun k hk => hB (Finset.mem_Icc.mp hk).1).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have hbA : 0 ≤ β * A := mul_nonneg hβ hA
  have h6 : a₁ ≤ 4 * β^2 * A / h := by
    rw [le_div_iff₀ hh]
    nlinarith only [h1, mul_le_mul_of_nonneg_left h0 (show 0 ≤ 2 * β by positivity)]
  have h7 : 2 * (β * A) ≤ 2 * (β * A) / h := le_div_self (by positivity) hh hh1
  have h8 : (K:ℝ) * (2 * (β * A)) ≤ 2 / h * (2 * (β * A)) :=
    mul_le_mul_of_nonneg_right hK2 (by positivity)
  have h9 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h6 zero_le_two)
    (h0.trans h7)) (show 0 ≤ 2 * β by positivity)
  have h10 : momentBound β * A / h = 8 * (2 * β * (2 * (4 * β^2 * A / h) + 2 * (β * A) / h)) +
      16 * (2 / h * (2 * (β * A))) := by
    unfold momentBound
    field_simp
    ring
  rw [h10]
  linarith only [h3, h2, h5, h8, h9]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
