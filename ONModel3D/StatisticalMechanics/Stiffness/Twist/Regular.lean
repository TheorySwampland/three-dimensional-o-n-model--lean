module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Limit

/-! Boundedness, continuity and the uniform modulus of the limiting transform.
The averaged transforms are uniformly bounded. The modulus compares two
momenta through the sum over one ball of large radius in units of the inverse
momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

open Filter
open scoped Topology ComplexConjugate

variable {K : Site → ℝ} {B C : ℝ} {k l d : Momentum}

theorem norm_limit_le (h : IsTame K C) (hB : ∀ n k, ‖transform K (fejer n) k‖ ≤ B)
    (hk : k ∈ zone) (h0 : k ≠ 0) : ‖limit K k‖ ≤ B :=
  le_of_tendsto (tendsto_fejer_transform h hk h0).norm (Eventually.of_forall fun n => hB n k)

/-- Comparison of two momenta through a common ball. -/
theorem limit_sub_le (h : IsTame K C) (hk : k ∈ zone) (h0 : k ≠ 0) (hl : l ∈ zone) (hl0 : l ≠ 0)
    {R : ℕ} (hR : 2 ≤ R) : ‖limit K k - limit K l‖ ≤
      1924 * (C * pieceConst) / (‖k‖ * R) + 1924 * (C * pieceConst) / (‖l‖ * R) +
        234 * C * (R * ‖k - l‖) := by
  have hr : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have h1 := (le_div_iff₀ (mul_pos (norm_pos_iff.mpr h0) hr)).mpr (limit_error h hk h0 hR)
  have h2 := (le_div_iff₀ (mul_pos (norm_pos_iff.mpr hl0) hr)).mpr (limit_error h hl hl0 hR)
  have h3 := transform_flat_sub h (R := R) (by omega) k l
  have he : limit K k - limit K l = (limit K k - transform K (flat R) k) -
      (limit K l - transform K (flat R) l) + (transform K (flat R) k - transform K (flat R) l) := by
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)

/-- One modulus of continuity for all pairs of momenta of comparable size. -/
theorem limit_modulus (h : IsTame K C) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ k l : Momentum, k ∈ zone → k ≠ 0 → l ∈ zone → ‖k‖ ≤ 4 →
      ‖k - l‖ ≤ η * ‖k‖ → l ≠ 0 ∧ ‖limit K l - limit K k‖ ≤ ε := by
  let A := 1924 * (C * pieceConst)
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (mul_nonneg h.nonneg pieceConst_pos.le)
  have hC := h.nonneg
  let M := 8 + 6 * A / ε
  have hM : 8 ≤ M := le_add_of_nonneg_right (by positivity)
  let η := min (1/2) (ε / (2 * (234 * C + 1) * (2 * M)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  refine ⟨η, hη, min_le_left _ _, fun k l hk h0 hl h4 hd => ?_⟩
  have hn : 0 < ‖k‖ := norm_pos_iff.mpr h0
  have h1 : ‖k‖ / 2 ≤ ‖l‖ := by
    have h2 := norm_sub_norm_le k l
    have h3 := mul_le_mul_of_nonneg_right (min_le_left (1/2) (ε / (2 * (234 * C + 1) * (2 * M)))) hn.le
    linarith only [h2, h3, hd]
  have hl0 : l ≠ 0 := norm_pos_iff.mp ((half_pos hn).trans_le h1)
  refine ⟨hl0, ?_⟩
  let R := ⌈M / ‖k‖⌉₊
  have hR1 : M / ‖k‖ ≤ R := Nat.le_ceil _
  have hR2 : (R:ℝ) ≤ 2 * M / ‖k‖ := by
    have h2 := (Nat.ceil_lt_add_one (show 0 ≤ M / ‖k‖ by positivity)).le
    have h3 : 1 ≤ M / ‖k‖ := (one_le_div hn).mpr (by linarith only [h4, hM])
    refine h2.trans ?_
    rw [mul_div_assoc]
    linarith only [h3]
  have hR : 2 ≤ R := by
    have h3 : 2 ≤ M / ‖k‖ := (le_div_iff₀ hn).mpr (by linarith only [h4, hM])
    exact_mod_cast h3.trans hR1
  have hr : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hkR : M ≤ ‖k‖ * R := by rwa [div_le_iff₀' hn] at hR1
  have hlR : M / 2 ≤ ‖l‖ * R := by
    have := mul_le_mul_of_nonneg_right h1 hr.le
    linarith only [this, hkR]
  have t1 : A / (‖k‖ * R) ≤ A / M := div_le_div_of_nonneg_left hA (by positivity) hkR
  have t2 : A / (‖l‖ * R) ≤ A / (M / 2) := div_le_div_of_nonneg_left hA (by positivity) hlR
  have t3 : A / M ≤ ε / 6 := by
    rw [div_le_iff₀ (by positivity)]
    have : 6 * A / ε * ε = 6 * A := div_mul_cancel₀ _ hε.ne'
    unfold M
    linarith only [this, hε]
  have t4 : R * ‖k - l‖ ≤ 2 * M * η := by
    refine (mul_le_mul hR2 hd (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have t5 : 234 * C * (R * ‖k - l‖) ≤ ε / 2 := by
    have h2 : (2 * (234 * C + 1) * (2 * M)) * η ≤ ε :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    have h3 := mul_le_mul_of_nonneg_left t4 (show 0 ≤ 234 * C by positivity)
    have h5 : 0 ≤ M * η := by positivity
    linarith only [h2, h3, h5]
  rw [norm_sub_rev]
  refine (limit_sub_le h hk h0 hl hl0 hR).trans ?_
  have t6 : A / (M / 2) = 2 * (A / M) := by field_simp
  rw [t6] at t2
  change A / (‖k‖ * R) + A / (‖l‖ * R) + _ ≤ _
  linarith only [t1, t2, t3, t5, hε]

theorem norm_le_four (hk : k ∈ zone) : ‖k‖ ≤ 4 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i =>
    (abs_le.mpr ⟨hk.1 i, hk.2 i⟩).trans Real.pi_le_four

theorem continuousOn_limit (h : IsTame K C) : ContinuousOn (limit K) (zone \ {0}) := by
  intro k hk
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η,hη,_,hm⟩ := limit_modulus h (half_pos hε)
  refine ⟨η * ‖k‖, mul_pos hη (norm_pos_iff.mpr hk.2), fun l hl hd => ?_⟩
  rw [dist_eq_norm] at hd ⊢
  rw [norm_sub_rev] at hd
  exact ((hm k l hk.1 hk.2 hl.1 (norm_le_four hk.1) hd.le).2).trans_lt (half_lt_self hε)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
