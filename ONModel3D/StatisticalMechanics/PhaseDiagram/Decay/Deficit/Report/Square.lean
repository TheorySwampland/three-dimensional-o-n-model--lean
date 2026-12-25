module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Power

/-! The square function inequalities for finite martingales with values in a real inner
product space, for a nonnegative weight on the tree of reports. The constants depend on
the exponent only. Both directions compare one power of the martingale from step to step;
the term linear in the new difference has the sum zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

open Finset

variable {K k : ℕ} {E : Type} {ξ : Record K}

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The term linear in the next difference has the sum zero. -/
theorem sum_inner {w : Record K → ℝ} {d : Fin K → Record K → E} (hd : Difference w d)
    (i : Fin K) {c : Record K → ℝ} {X : Record K → E} (hc : Known i.val c) (hX : Known i.val X) :
    ∑ ξ, w ξ * (c ξ * inner ℝ (X ξ) (d i ξ)) = 0 := by
  have h : ∑ ξ, w ξ * (c ξ * inner ℝ (X ξ) (d i ξ)) = ∑ _ξ : Record K, (0:ℝ) := by
    refine sum_eq_of_block (k := i.val) fun ξ => ?_
    have h1 : ∑ ξ' ∈ block i.val ξ, w ξ' * (c ξ' * inner ℝ (X ξ') (d i ξ')) =
        c ξ * inner ℝ (X ξ) (∑ ξ' ∈ block i.val ξ, w ξ' • d i ξ') := by
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ' h' => ?_
      rw [hc _ _ (mem_block.mp h'), hX _ _ (mem_block.mp h'), real_inner_smul_right]
      ring
    rw [h1, hd.centred, inner_zero_right, mul_zero, Finset.sum_const_zero]
  rw [h, Finset.sum_const_zero]

/-- The sum of the squares of the first differences. -/
def square (d : Fin K → Record K → E) (k : ℕ) (ξ : Record K) : ℝ :=
  partialSum (fun i ξ => ‖d i ξ‖^2) k ξ

omit [InnerProductSpace ℝ E] in
theorem square_top (d : Fin K → Record K → E) : square d K ξ = ∑ k, ‖d k ξ‖^2 :=
  partialSum_top _

omit [InnerProductSpace ℝ E] in
theorem square_nonneg (d : Fin K → Record K → E) : 0 ≤ square d k ξ := by
  unfold square partialSum
  exact Finset.sum_nonneg fun i _ => sq_nonneg ‖d i ξ‖

omit [InnerProductSpace ℝ E] in
theorem known_square {d : Fin K → Record K → E} (h : ∀ i : Fin K, Known (i.val+1) (d i)) :
    Known k (square d k) :=
  adapted_partialSum fun i => (h i).comp fun x => ‖x‖^2

omit [InnerProductSpace ℝ E] in
theorem square_succ (d : Fin K → Record K → E) (h : k < K) :
    square d (k+1) ξ = square d k ξ + ‖d ⟨k, h⟩ ξ‖^2 := partialSum_step _ h

theorem norm_succ (d : Fin K → Record K → E) (h : k < K) : ‖partialSum d (k+1) ξ‖^2 =
    ‖partialSum d k ξ‖^2 + 2 * inner ℝ (partialSum d k ξ) (d ⟨k, h⟩ ξ) + ‖d ⟨k, h⟩ ξ‖^2 := by
  rw [partialSum_step d h, norm_add_sq_real]

omit [InnerProductSpace ℝ E] in
theorem sq_le_maximal (d : Fin K → Record K → E) (h : k < K) :
    ‖d ⟨k, h⟩ ξ‖^2 ≤ 4 * maximal d ξ^2 := by
  have h1 : d ⟨k, h⟩ ξ = partialSum d (k+1) ξ - partialSum d k ξ := by
    rw [partialSum_step d h, add_sub_cancel_left]
  have h2 := norm_sub_le (partialSum d (k+1) ξ) (partialSum d k ξ)
  rw [← h1] at h2
  have h3 : ‖d ⟨k, h⟩ ξ‖ ≤ 2 * maximal d ξ := by
    linarith [le_maximal (ξ := ξ) d (Nat.succ_le_of_lt h), le_maximal (ξ := ξ) d h.le]
  nlinarith [norm_nonneg (d ⟨k, h⟩ ξ)]

/-- The square function is bounded by the end of the martingale. -/
theorem square_le {p : ℝ} (hp : 2 ≤ p) : ∃ C > 0, ∀ (K : ℕ) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : Record K → ℝ) (d : Fin K → Record K → E), (∀ ξ, 0 ≤ w ξ) →
    Difference w d → ∑ ξ, w ξ * (∑ k, ‖d k ξ‖^2) ^ (p/2) ≤
      C * ∑ ξ, w ξ * ‖partialSum d K ξ‖ ^ p := by
  have hr : 1 ≤ p/2 := by linarith
  have hD : 0 < p/(p-1) := div_pos (by linarith) (by linarith)
  refine ⟨2 * (p/2 * ((2 * (p/2)) ^ (p/2) * 5 ^ (p/2))) * (p/(p-1)) ^ p, by positivity,
    fun K E _ _ w d hw hd => ?_⟩
  have h1 : ∀ k ≤ K, ∑ ξ, w ξ * (square d k ξ ^ (p/2) - p/2 * (square d k ξ ^ (p/2-1) *
      (‖partialSum d k ξ‖^2 + 4 * maximal d ξ^2))) ≤ 0 := by
    intro k
    induction k with
    | zero =>
      refine fun _ => Finset.sum_nonpos fun ξ _ => mul_nonpos_of_nonneg_of_nonpos (hw ξ) ?_
      have h2 : square d 0 ξ = 0 := partialSum_zero _
      rw [h2, Real.zero_rpow (by linarith), zero_sub, neg_nonpos]
      positivity
    | succ k ih =>
      intro hk
      have h2 := sum_inner hd ⟨k, hk⟩ ((known_square hd.known).comp fun x => p * x ^ (p/2-1))
        (adapted_partialSum hd.known)
      refine le_trans ?_ (ih (by omega))
      rw [← sub_zero (∑ ξ, w ξ * (square d k ξ ^ (p/2) - _)), ← h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun ξ _ => ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (hw ξ)
      have h3 := square_step (N := ‖partialSum d k ξ‖^2) hr (square_nonneg d (k := k) (ξ := ξ))
        (sq_le_maximal d hk) (by rw [← norm_succ d hk]; positivity)
      rw [← norm_succ d hk, ← square_succ d hk] at h3
      linarith
  have h2 : ∑ ξ, w ξ * (square d K ξ ^ (p/2) - 2 * (p/2 * ((2 * (p/2)) ^ (p/2) * 5 ^ (p/2))) *
      maximal d ξ ^ p) ≤ 2 * ∑ ξ, w ξ * (square d K ξ ^ (p/2) - p/2 * (square d K ξ ^ (p/2-1) *
        (‖partialSum d K ξ‖^2 + 4 * maximal d ξ^2))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ _ => ?_
    rw [mul_left_comm (2:ℝ) (w ξ)]
    refine mul_le_mul_of_nonneg_left ?_ (hw ξ)
    have h3 := square_nonneg d (k := K) (ξ := ξ)
    have h4 := young_small hr h3 (by positivity : 0 ≤ 5 * maximal d ξ^2)
      (by linarith : 1 ≤ 2 * (p/2))
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← rpow_half (maximal_nonneg d)] at h4
    have h5 : ‖partialSum d K ξ‖^2 ≤ maximal d ξ^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_maximal d le_rfl) 2
    have h6 := mul_le_mul_of_nonneg_left (by linarith :
      ‖partialSum d K ξ‖^2 + 4 * maximal d ξ^2 ≤ 5 * maximal d ξ^2)
      (Real.rpow_nonneg h3 (p/2-1))
    have h7 := mul_le_mul_of_nonneg_left (h6.trans h4) (by linarith : 0 ≤ p/2)
    have h8 : p/2 * (square d K ξ ^ (p/2) / (2 * (p/2))) = square d K ξ ^ (p/2) / 2 := by
      field_simp
    rw [mul_add (p/2) (_ / _), h8] at h7
    linarith
  have h3 := h2.trans (mul_nonpos_of_nonneg_of_nonpos zero_le_two (h1 K le_rfl))
  simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (w _), ← Finset.mul_sum] at h3
  have h4 := mul_le_mul_of_nonneg_left (doob (by linarith : 1 < p) hw hd)
    (by positivity : 0 ≤ 2 * (p/2 * ((2 * (p/2)) ^ (p/2) * 5 ^ (p/2))))
  simp only [← square_top]
  linarith

/-- The maximal function is bounded by the square function. -/
theorem maximal_le {p : ℝ} (hp : 2 ≤ p) : ∃ C > 0, ∀ (K : ℕ) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : Record K → ℝ) (d : Fin K → Record K → E), (∀ ξ, 0 ≤ w ξ) →
    Difference w d → ∑ ξ, w ξ * maximal d ξ ^ p ≤
      C * ∑ ξ, w ξ * (∑ k, ‖d k ξ‖^2) ^ (p/2) := by
  have hr : 1 ≤ p/2 := by linarith
  have hD : 0 < p/(p-1) := div_pos (by linarith) (by linarith)
  obtain ⟨C, hC, h⟩ := sq_add_rpow_le hr
  obtain ⟨B, hB⟩ : ∃ B, B = (p/(p-1)) ^ p * C := ⟨_, rfl⟩
  have hB0 : 0 < B := hB ▸ by positivity
  refine ⟨2 * (B * ((2 * B + 1) ^ (p/2) + 1)), by positivity, fun K E _ _ w d hw hd => ?_⟩
  have h1 : ∀ k ≤ K, ∑ ξ, w ξ * ((‖partialSum d k ξ‖^2) ^ (p/2) -
      C * (((maximal d ξ^2) ^ (p/2-1) + square d K ξ ^ (p/2-1)) * square d k ξ)) ≤ 0 := by
    intro k
    induction k with
    | zero =>
      refine fun _ => Finset.sum_nonpos fun ξ _ => mul_nonpos_of_nonneg_of_nonpos (hw ξ) ?_
      have h2 : square d 0 ξ = 0 := partialSum_zero _
      rw [h2, partialSum_zero, norm_zero, zero_pow two_ne_zero, Real.zero_rpow (by linarith)]
      simp
    | succ k ih =>
      intro hk
      have h2 := sum_inner hd ⟨k, hk⟩ ((adapted_partialSum hd.known).comp
        fun x => 2 * (p/2) * (‖x‖^2) ^ (p/2-1)) (adapted_partialSum hd.known)
      refine le_trans ?_ (ih (by omega))
      rw [← add_zero (∑ ξ, w ξ * ((‖partialSum d k ξ‖^2) ^ (p/2) - _)), ← h2,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ξ _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hw ξ)
      have h3 := h _ _ _ (norm_nonneg _) (norm_nonneg _)
        (abs_real_inner_le_norm (partialSum d k ξ) (d ⟨k, hk⟩ ξ))
      rw [← norm_succ d hk] at h3
      have h4 : (‖partialSum d k ξ‖^2) ^ (p/2-1) ≤ (maximal d ξ^2) ^ (p/2-1) :=
        Real.rpow_le_rpow (sq_nonneg _)
          (pow_le_pow_left₀ (norm_nonneg _) (le_maximal d (by omega)) 2) (by linarith)
      have h5 : (‖d ⟨k, hk⟩ ξ‖^2) ^ (p/2-1) ≤ square d K ξ ^ (p/2-1) := by
        refine Real.rpow_le_rpow (sq_nonneg _) ?_ (by linarith)
        rw [square_top]
        exact Finset.single_le_sum (f := fun i => ‖d i ξ‖^2) (fun i _ => sq_nonneg _)
          (Finset.mem_univ _)
      have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add h4 h5)
        (sq_nonneg ‖d ⟨k, hk⟩ ξ‖)) hC.le
      rw [add_mul, ← rpow_split hr (sq_nonneg _)] at h6
      rw [square_succ d hk]
      linarith
  have h2 : ∑ ξ, w ξ * (B * ((‖partialSum d K ξ‖^2) ^ (p/2)) - C * (maximal d ξ ^ p / 2 +
      B * ((2 * B + 1) ^ (p/2) + 1) * square d K ξ ^ (p/2))) ≤
      B * ∑ ξ, w ξ * ((‖partialSum d K ξ‖^2) ^ (p/2) - C * (((maximal d ξ^2) ^ (p/2-1) +
        square d K ξ ^ (p/2-1)) * square d K ξ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ _ => ?_
    rw [mul_left_comm B (w ξ)]
    refine mul_le_mul_of_nonneg_left ?_ (hw ξ)
    have h3 := square_nonneg d (k := K) (ξ := ξ)
    have h4 := young_small hr (sq_nonneg (maximal d ξ)) h3 (by linarith : 1 ≤ 2 * B + 1)
    rw [← rpow_half (maximal_nonneg d)] at h4
    have h5 : B * (maximal d ξ ^ p / (2 * B + 1)) ≤ maximal d ξ ^ p / 2 := by
      have h6 := Real.rpow_nonneg (maximal_nonneg d (ξ := ξ)) p
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) two_pos]
      linarith
    have h6 := mul_le_mul_of_nonneg_left h4 hB0.le
    rw [mul_add] at h6
    rw [add_mul, ← rpow_split hr h3]
    have h7 := mul_le_mul_of_nonneg_left (h6.trans (add_le_add h5 le_rfl)) hC.le
    linarith
  have h3 := h2.trans (mul_nonpos_of_nonneg_of_nonpos hB0.le (h1 K le_rfl))
  simp only [← rpow_half (norm_nonneg _), mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_left_comm (w _), ← Finset.mul_sum, mul_div_assoc',
    ← Finset.sum_div] at h3
  have h4 := mul_le_mul_of_nonneg_left (doob (by linarith : 1 < p) hw hd) hC.le
  simp only [← square_top]
  refine le_of_mul_le_mul_left ?_ hC
  rw [← mul_assoc, mul_comm C (_ ^ p), ← hB] at h4
  linarith

/-- The square function inequalities for a finite martingale. -/
theorem square_function {p : ℝ} (hp : 2 ≤ p) : ∃ C > 0, ∀ (K : ℕ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : Record K → ℝ)
    (d : Fin K → Record K → E), (∀ ξ, 0 ≤ w ξ) → Difference w d →
    (∑ ξ, w ξ * maximal d ξ ^ p ≤ C * ∑ ξ, w ξ * (∑ k, ‖d k ξ‖^2) ^ (p/2)) ∧
    (∑ ξ, w ξ * (∑ k, ‖d k ξ‖^2) ^ (p/2) ≤ C * ∑ ξ, w ξ * ‖partialSum d K ξ‖ ^ p) := by
  obtain ⟨A, hA, h1⟩ := maximal_le hp
  obtain ⟨B, hB, h2⟩ := square_le hp
  refine ⟨A + B, by positivity, fun K E _ _ w d hw hd => ⟨(h1 K E w d hw hd).trans ?_,
    (h2 K E w d hw hd).trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun ξ _ =>
      mul_nonneg (hw ξ) (Real.rpow_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) _))
  · exact mul_le_mul_of_nonneg_right (by linarith)
      (Finset.sum_nonneg fun ξ _ => mul_nonneg (hw ξ) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
