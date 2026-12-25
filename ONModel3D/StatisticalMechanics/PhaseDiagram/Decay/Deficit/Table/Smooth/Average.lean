module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! The uniform average of a polynomial over a symmetric interval of even points
is a polynomial of no larger degree in the length, the elementary replacement
of the discrete orthogonal polynomials in positive/branching.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Smooth

open Finset Polynomial


/-- The sum of a function over the even points `2 y`, `|y| ≤ t`. -/
def total (t : ℕ) (f : ℤ → ℝ) : ℝ := f 0 + ∑ j ∈ range t, (f (2*(j+1)) + f (-(2*(j+1))))

theorem total_add (t : ℕ) (f g : ℤ → ℝ) : total t (fun x => f x + g x) = total t f + total t g := by
  simp only [total, sum_add_distrib]; ring

theorem total_mul (t : ℕ) (a : ℝ) (f : ℤ → ℝ) : total t (fun x => a * f x) = a * total t f := by
  simp only [total, mul_sum, mul_add]

theorem sum_even (t : ℕ) (f : ℤ → ℝ) : ∑ y ∈ Icc (-(t:ℤ)) t, f (2*y) = total t f := by
  induction t with
  | zero => simp [total]
  | succ t ih =>
    have h : Icc (-((t+1:ℕ):ℤ)) ((t+1:ℕ):ℤ) =
        insert ((t:ℤ)+1) (insert (-((t:ℤ)+1)) (Icc (-(t:ℤ)) t)) := by
      ext y; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [h, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih]
    simp only [total, sum_range_succ, mul_neg]
    ring

/-- The even monic polynomials with the roots `0, ±2, …`. -/
def central (k : ℕ) : ℝ[X] := ∏ i ∈ range k, (X ^ 2 - C ((2*(i:ℝ))^2))

theorem central_monic (k : ℕ) : (central k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_pow_sub_C _ two_ne_zero

theorem central_degree (k : ℕ) : (central k).natDegree = 2 * k := by
  rw [central, natDegree_prod_of_monic _ _ fun _ _ => monic_X_pow_sub_C _ two_ne_zero]
  simp only [natDegree_X_pow_sub_C, sum_const, card_range, smul_eq_mul, mul_comm]

/-- The average of the central polynomial. -/
def lift (k : ℕ) : ℝ[X] :=
  C (4^k / (2*(k:ℝ)+1)) * ∏ i ∈ range k, ((X - C (i:ℝ)) * (X + C ((i:ℝ)+1)))

theorem lift_degree (k : ℕ) : (lift k).natDegree ≤ 2 * k := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans (by simp [mul_comm])
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_sub_C, natDegree_X_add_C]

theorem upper_ratio (u : ℝ) (k : ℕ) : u * ∏ i ∈ range k, ((u - i) * (u + (i+1))) =
    (u + k) * ∏ i ∈ range k, (u^2 - (i:ℝ)^2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, ← mul_assoc, ih]
    push_cast; ring

theorem lower_ratio (u : ℝ) (k : ℕ) : u * ∏ i ∈ range k, ((u - 1 - i) * (u - 1 + (i+1))) =
    (u - k) * ∏ i ∈ range k, (u^2 - (i:ℝ)^2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, ← mul_assoc, ih]
    push_cast; ring

theorem central_eval (k : ℕ) (u : ℝ) :
    (central k).eval (2*u) = 4^k * ∏ i ∈ range k, (u^2 - (i:ℝ)^2) := by
  rw [central, eval_prod, ← card_range k, ← prod_const, card_range, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [eval_sub, eval_pow, eval_X, eval_C]; ring

theorem central_even (k : ℕ) (u : ℝ) : (central k).eval (-u) = (central k).eval u := by
  simp [central, eval_prod]

theorem central_total (k t : ℕ) :
    total t (fun x => (central k).eval (x:ℝ)) = (2*(t:ℝ)+1) * (lift k).eval (t:ℝ) := by
  have hk : (2*(k:ℝ)+1) ≠ 0 := by positivity
  induction t with
  | zero =>
    rcases k with - | k
    · simp [total, central, lift]
    · simp [total, central, lift, eval_mul, prod_range_succ', eval_prod]
  | succ t ih =>
    have hs : total (t+1) (fun x => (central k).eval (x:ℝ)) = total t (fun x => (central k).eval (x:ℝ)) +
        2 * (central k).eval (2*((t:ℝ)+1)) := by
      simp only [total, sum_range_succ]
      push_cast
      rw [central_even]; ring
    have hu : (t:ℝ)+1 ≠ 0 := by positivity
    have h1 := upper_ratio ((t:ℝ)+1) k
    have h2 := lower_ratio ((t:ℝ)+1) k
    rw [hs, ih, central_eval]
    simp only [lift, eval_mul, eval_C, eval_prod, eval_sub, eval_add, eval_X]
    simp only [add_sub_cancel_right] at h2
    push_cast
    set A := ∏ i ∈ range k, (((t:ℝ)+1 - i) * ((t:ℝ)+1 + (i+1)))
    set B := ∏ i ∈ range k, (((t:ℝ) - i) * ((t:ℝ) + (i+1)))
    set E := ∏ i ∈ range k, (((t:ℝ)+1)^2 - (i:ℝ)^2)
    have h3 : (2*(t:ℝ)+1) * B + 2*(2*(k:ℝ)+1) * E = (2*((t:ℝ)+1)+1) * A := mul_left_cancel₀ hu (by
      linear_combination (2*(t:ℝ)+1) * h2 - (2*((t:ℝ)+1)+1) * h1)
    have h4 : (4:ℝ)^k * E = 4^k/(2*(k:ℝ)+1) * ((2*(k:ℝ)+1) * E) := by field_simp
    rw [h4]
    linear_combination 4^k/(2*(k:ℝ)+1) * h3

/-- Averages of polynomials are polynomials in the length. -/
theorem exists_average (K : ℕ) (P : ℝ[X]) (hP : P.degree < K) : ∃ p : ℝ[X], p.degree < K ∧
    ∀ t : ℕ, total t (fun x => P.eval (x:ℝ)) = (2*(t:ℝ)+1) * p.eval (t:ℝ) := by
  induction K generalizing P with
  | zero =>
    have : P = 0 := by simpa using hP
    exact ⟨0, by simp, by simp [this, total]⟩
  | succ K ih =>
    obtain ⟨M, hM, hd, m, hm, htot⟩ : ∃ M : ℝ[X], M.Monic ∧ M.natDegree = K ∧ ∃ m : ℝ[X],
        m.natDegree ≤ K ∧ ∀ t : ℕ, total t (fun x => M.eval (x:ℝ)) = (2*(t:ℝ)+1) * m.eval (t:ℝ) := by
      rcases Nat.even_or_odd' K with ⟨k, hk | hk⟩
      · exact ⟨central k, central_monic k, by rw [central_degree, hk], lift k,
          hk ▸ lift_degree k, central_total k⟩
      · refine ⟨X * central k, monic_X.mul (central_monic k), ?_, 0, by simp, fun t => ?_⟩
        · rw [monic_X.natDegree_mul (central_monic k), central_degree, natDegree_X, hk, add_comm]
        · simp only [total, eval_mul, eval_X, eval_zero, mul_zero]
          push_cast
          simp [central_even]
    let a := P.coeff K
    have hQ : (P - C a * M).degree < K := by
      rw [degree_lt_iff_coeff_zero] at hP ⊢
      intro n hn
      rw [coeff_sub, coeff_C_mul]
      rcases hn.eq_or_lt with rfl | hn
      · have : M.coeff K = 1 := by simpa [Monic, leadingCoeff, hd] using hM
        rw [this]; simp [a]
      · rw [hP n hn, coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)]; simp
    obtain ⟨p, hp, hpt⟩ := ih _ hQ
    refine ⟨p + C a * m, ?_, fun t => ?_⟩
    · refine (degree_add_le _ _).trans_lt (max_lt (hp.trans (by exact_mod_cast K.lt_succ_self)) ?_)
      refine degree_le_natDegree.trans_lt ?_
      exact_mod_cast ((natDegree_C_mul_le _ _).trans hm).trans_lt K.lt_succ_self
    · have he : (fun x : ℤ => P.eval (x:ℝ)) =
          fun x : ℤ => (P - C a * M).eval (x:ℝ) + a * M.eval (x:ℝ) := by
        ext x; simp
      rw [he, total_add, total_mul, hpt, htot]
      simp only [eval_add, eval_mul, eval_C]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Smooth
end
