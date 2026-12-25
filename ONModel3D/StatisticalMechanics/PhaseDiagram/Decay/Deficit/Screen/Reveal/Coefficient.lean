module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Law
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Posterior

/-! Combinations of the signals along a protocol: the increments of their posterior means are
bounded by those of a combination with nonnegative weights. The common bound of the variation in
non-gaussianity/positive/coarse.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω : Type} [Fintype V] [MeasurableSpace Ω] {K k : ℕ} {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} {ξ : Record K} {v W : V → ℝ} {θ g : ℝ}

/-- A combination of the signals. -/
def read (q : V → Ω → ℝ) (v : V → ℝ) (ω : Ω) : ℝ := ∑ x, v x * q x ω

/-- The increment of the posterior mean of a combination. -/
def shift (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (v : V → ℝ) (i : Fin K)
    (ξ : Record K) : ℝ :=
  P.cond q μ (i.val+1) (fun _ => read q v) ξ - P.cond q μ i.val (fun _ => read q v) ξ

/-- A known lower bound of the square of the increment. -/
def rate (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (W : V → ℝ) (i : Fin K)
    (ξ : Record K) : ℝ := (P.gain i ξ * P.cov q μ i.val (read q W) (q (P.site i)) ξ / 2) ^ 2

theorem known_rate (i : Fin K) : Known i.val (rate P q μ W i) := fun ξ ξ' h => by
  rw [rate, rate, P.adapted i ξ ξ' h, P.known_cov ξ ξ' h]

variable [IsProbabilityMeasure μ]

theorem integrable_read (hq : Regular q μ) (v : V → ℝ) : Integrable (read q v) μ :=
  integrable_finsetSum _ fun x _ => (hq.integrable x).const_mul (v x)

theorem cond_read (hq : Regular q μ) (v : V → ℝ) (k : ℕ) (ξ : Record K) :
    P.cond q μ k (fun _ => read q v) ξ = ∑ x, v x * P.cond q μ k (fun _ => q x) ξ := by
  unfold read
  rw [P.cond_sum hq univ (Φ := fun x _ ω => v x * q x ω) fun x _ _ =>
    (hq.integrable x).const_mul (v x)]
  exact Finset.sum_congr rfl fun x _ => P.cond_smul (v x)

theorem cov_read (hq : Regular q μ) (v : V → ℝ) (k : ℕ) (y : V) (ξ : Record K) :
    P.cov q μ k (read q v) (q y) ξ = ∑ x, v x * P.cov q μ k (q x) (q y) ξ := by
  have h1 : (fun (_ : Record K) ω => read q v ω * q y ω) =
      fun _ ω => ∑ x, v x * (q x ω * q y ω) := by
    funext _ ω
    simp only [read, Finset.sum_mul, mul_assoc]
  rw [Protocol.cov, h1, P.cond_sum hq univ (Φ := fun x _ ω => v x * (q x ω * q y ω)) fun x _ _ =>
    (hq.integrable_mul y (hq.integrable x)).const_mul (v x), cond_read hq, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [P.cond_smul, Protocol.cov]
  ring

omit [Fintype V] in
theorem abs_cov_signal (hq : Regular q μ) (x y : V) (k : ℕ) (ξ : Record K) :
    |P.cov q μ k (q x) (q y) ξ| ≤ 2 := by
  have h1 (x : V) : |P.cond q μ k (fun _ => q x) ξ| ≤ 1 :=
    (P.abs_cond_le hq fun _ => hq.integrable x).trans
      (P.cond_le hq (fun _ => (hq.integrable x).abs) fun _ ω => hq.bound x ω)
  have hi := hq.integrable_mul y (hq.integrable x)
  have h2 : |P.cond q μ k (fun _ ω => q x ω * q y ω) ξ| ≤ 1 :=
    (P.abs_cond_le hq fun _ => hi).trans (P.cond_le hq (fun _ => hi.abs) fun _ ω => by
      rw [abs_mul]
      exact (mul_le_mul (hq.bound x ω) (hq.bound y ω) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1))
  have h3 : |P.cond q μ k (fun _ => q x) ξ * P.cond q μ k (fun _ => q y) ξ| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (h1 x) (h1 y) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact (abs_sub _ _).trans (by linarith)

theorem cov_read_le (hq : Regular q μ) (hW : ∀ x, 0 ≤ W x) (k : ℕ) (y : V) (ξ : Record K) :
    P.cov q μ k (read q W) (q y) ξ ≤ 2 * ∑ x, W x := by
  rw [cov_read hq, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_cov_signal hq x y k ξ)) (hW x)

/-- The covariance of a combination is dominated through its coefficients. -/
theorem abs_cov_read (hq : Regular q μ) (hc : ∀ x y, Correlated q μ (q x) (q y))
    (hv : ∀ x, |v x| ≤ θ * W x) (k : ℕ) (y : V) (ξ : Record K) :
    |P.cov q μ k (read q v) (q y) ξ| ≤ θ * P.cov q μ k (read q W) (q y) ξ := by
  rw [cov_read hq, cov_read hq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have h := (hc x y).cov_nonneg hq (hq.integrable x) (hq.integrable y)
    (hq.integrable_mul y (hq.integrable x)) P k ξ
  rw [abs_mul, abs_of_nonneg h, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hv x) h

theorem rate_le (hq : Regular q μ) (i : Fin K) (ξ : Record K) :
    rate P q μ W i ξ ≤ shift P q μ W i ξ ^ 2 := by
  have h1 := P.factor_pos hq i ξ (ξ i)
  have h2 := (factor_mem (P.nonneg i ξ) (P.le_half i ξ) (P.abs_signal_le hq i ξ) (ξ i)).2
  rw [shift, P.cond_step hq i (integrable_read hq W), rate, div_pow, div_pow,
    div_le_div_iff₀ (by norm_num) (by positivity)]
  have h3 : (1 + P.gain i ξ * sign (ξ i) * P.signal q μ i ξ) ^ 2 ≤ 2 ^ 2 :=
    pow_le_pow_left₀ h1.le h2 2
  refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans_eq ?_
  linear_combination (-(P.gain i ξ * P.cov q μ i.val (read q W) (q (P.site i)) ξ) ^ 2 * 2 ^ 2) *
    Report.sign_mul_self (ξ i)

theorem abs_shift_le (hq : Regular q μ) (hc : ∀ x y, Correlated q μ (q x) (q y))
    (hv : ∀ x, |v x| ≤ θ * W x) (i : Fin K) (ξ : Record K) : |shift P q μ v i ξ| ≤
      4 * θ * (P.gain i ξ * P.cov q μ i.val (read q W) (q (P.site i)) ξ / 2) := by
  have h1 := P.factor_pos hq i ξ (ξ i)
  have h2 := (factor_mem (P.nonneg i ξ) (P.le_half i ξ) (P.abs_signal_le hq i ξ) (ξ i)).1
  have h3 : |sign (ξ i)| = 1 := by rcases sign_eq (ξ i) with h | h <;> simp [h]
  rw [shift, P.cond_step hq i (integrable_read hq v), abs_div, abs_of_pos h1, div_le_iff₀ h1,
    abs_mul, abs_mul, h3, mul_one, abs_of_nonneg (P.nonneg i ξ)]
  have h4 := mul_le_mul_of_nonneg_left (abs_cov_read (P := P) hq hc hv i.val (P.site i) ξ)
    (P.nonneg i ξ)
  have h5 := mul_le_mul_of_nonneg_left h2
    ((mul_nonneg (P.nonneg i ξ) (abs_nonneg _)).trans h4)
  linarith

/-- The increments of a combination are bounded martingale differences. -/
theorem bounded_shift (hq : Regular q μ) (hc : ∀ x y, Correlated q μ (q x) (q y))
    (hθ : 0 ≤ θ) (hW : ∀ x, 0 ≤ W x) (hv : ∀ x, |v x| ≤ θ * W x) (hg : ∀ i ξ, P.gain i ξ ≤ g) :
    Bounded (P.law q μ fun _ _ => 1) (shift P q μ v)
      (fun i ξ => (4 * θ) ^ 2 * rate P q μ W i ξ) (4 * θ * (g * ∑ x, W x)) where
  weight := P.law_nonneg hq fun _ _ => zero_le_one
  difference := P.cond_difference hq _
  bound i ξ := by
    refine (abs_shift_le hq hc hv i ξ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 := mul_le_mul (hg i ξ) (cov_read_le (P := P) hq hW i.val (P.site i) ξ)
      ((abs_nonneg _).trans ((abs_cov_read hq hc (v := W) (θ := 1)
        (fun x => by rw [one_mul, abs_of_nonneg (hW x)]) i.val (P.site i) ξ).trans_eq (one_mul _)))
      ((P.nonneg i ξ).trans (hg i ξ))
    linarith
  known i := (known_rate i).comp _
  nonneg i ξ := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  variance i ξ := Finset.sum_le_sum fun ξ' _ => by
    refine mul_le_mul_of_nonneg_left ?_ (P.law_nonneg hq (fun _ _ => zero_le_one) ξ')
    rw [rate, ← mul_pow, ← sq_abs (shift P q μ v i ξ')]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_shift_le hq hc hv i ξ') 2

theorem partialSum_shift (hq : Regular q μ) (hk : k ≤ K) (ξ : Record K) :
    partialSum (shift P q μ v) k ξ =
      P.cond q μ k (fun _ => read q v) ξ - ∫ ω, read q v ω ∂μ := by
  induction k with
  | zero =>
    rw [partialSum_zero, P.cond_posterior hq (integrable_read hq v)]
    simp [Protocol.mass_zero, Protocol.like_zero]
  | succ k ih =>
    rw [partialSum_step _ hk, ih (Nat.le_of_succ_le hk), shift]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
