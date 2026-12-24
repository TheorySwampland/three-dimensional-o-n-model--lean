module

public import ONModel3D.StatisticalMechanics.Stiffness.Joint.Converge

/-! Families of observables with even moments of a given scale are closed under sums
and products. The first two terms of the expansion of a power of a sum are
separated from a remainder with the square of the small term as a factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint

/-- The coefficient of the square of the small term. -/
def secondRest {𝒜 : Type} [CommRing 𝒜] (x b : 𝒜) : ℕ → 𝒜
  | 0 => 0
  | n+1 => (n+1 : ℕ) * b^n + x * secondRest x b n

/-- The coefficient of the small term. -/
def firstRest {𝒜 : Type} [CommRing 𝒜] (x b : 𝒜) : ℕ → 𝒜
  | 0 => 0
  | n+1 => x * firstRest x b n + b^n

theorem pow_eq_secondRest {𝒜 : Type} [CommRing 𝒜] (a b : 𝒜) (n : ℕ) :
    (a + b)^(n+1) = b^(n+1) + (n+1 : ℕ) * (a * b^n) + a^2 * secondRest (a + b) b n := by
  induction n with
  | zero => simp [secondRest, add_comm]
  | succ n ih =>
    rw [pow_succ', ih, secondRest]
    push_cast
    ring

theorem pow_eq_firstRest {𝒜 : Type} [CommRing 𝒜] (a b : 𝒜) (n : ℕ) :
    (a + b)^n = b^n + a * firstRest (a + b) b n := by
  induction n with
  | zero => simp [firstRest]
  | succ n ih =>
    rw [firstRest, pow_succ']
    conv_lhs => rw [ih]
    ring

namespace System

variable {𝒜 : Type} [CommRing 𝒜] [Algebra ℝ 𝒜] {κ c m : ℝ} {S : System 𝒜 κ c m}
  {ι : Type} {a b : ι → 𝒜} {t u : ι → ℝ}

/-- The size of an indexed family in every even moment, with `t` in the place of the
mean square. -/
def HasScale (S : System 𝒜 κ c m) (t : ι → ℝ) (a : ι → 𝒜) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ i, S.mean (a i ^ (2*n)) ≤ C * t i ^ n

theorem hasScale_const (a₀ : 𝒜) : HasScale S (fun _ : ι => 1) fun _ => a₀ := fun n =>
  ⟨S.mean (a₀ ^ (2*n)) + 1, by linarith [S.mean_even_nonneg a₀ n], fun _ => by
    rw [one_pow, mul_one]
    linarith⟩

theorem mean_mul_le {x y : 𝒜} {A B r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (h : S.mean (x^2) * S.mean (y^2) ≤ (A * B) * r^2) : S.mean (x * y) ≤ (A + B) * r := by
  refine abs_le_of_sq_le_sq' ((S.mean_mul_sq_le x y).trans (h.trans ?_)) (by positivity) |>.2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [hA, hB, mul_nonneg hA hB]) (sq_nonneg r)

theorem HasScale.mul (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, 0 ≤ u i) (ha : HasScale S t a)
    (hb : HasScale S u b) : HasScale S (fun i => t i * u i) fun i => a i * b i := by
  intro n
  obtain ⟨A, hA, h1⟩ := ha (2*n)
  obtain ⟨B, hB, h2⟩ := hb (2*n)
  refine ⟨A + B, by positivity, fun i => ?_⟩
  rw [mul_pow]
  refine mean_mul_le hA.le hB.le (pow_nonneg (mul_nonneg (ht i) (hu i)) n) ?_
  have h3 := h1 i
  have h4 := h2 i
  rw [mul_comm 2 (2*n), pow_mul] at h3 h4
  refine (mul_le_mul h3 h4 (S.mean_sq_nonneg' _) (mul_nonneg hA.le (pow_nonneg (ht i) _))).trans_eq ?_
  ring

theorem HasScale.add (ht : ∀ i, 0 ≤ t i) (ha : HasScale S t a) (hb : HasScale S t b) :
    HasScale S t fun i => a i + b i := by
  intro n
  choose A hA h1 using ha
  choose B hB h2 using hb
  refine ⟨∑ j ∈ Finset.range (2*n+1), (A j + B (2*n-j)) * ((2*n).choose j : ℝ) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => mul_nonneg
      (add_pos (hA j) (hB _)).le (Nat.cast_nonneg _)) one_pos, fun i => ?_⟩
  rw [add_pow, map_sum, add_mul, one_mul, Finset.sum_mul]
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j hj => ?_) (pow_nonneg (ht i) n)
  rw [mul_comm _ ((2*n).choose j : 𝒜), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm,
    mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine mean_mul_le (hA j).le (hB _).le (pow_nonneg (ht i) n) ?_
  have h3 := h1 j i
  have h4 := h2 (2*n-j) i
  rw [mul_comm 2, pow_mul] at h3 h4
  refine (mul_le_mul h3 h4 (S.mean_sq_nonneg' _)
    (mul_nonneg (hA j).le (pow_nonneg (ht i) _))).trans_eq ?_
  rw [mul_mul_mul_comm, ← pow_add, ← pow_mul]
  congr 2
  have := Finset.mem_range.mp hj
  omega

theorem HasScale.congr (h : HasScale S t a) (hu : ∀ i, t i = u i) : HasScale S u a := by
  rwa [show u = t from funext fun i => (hu i).symm]

theorem HasScale.pow_one (ha : HasScale S (fun _ : ι => 1) a) (k : ℕ) :
    HasScale S (fun _ : ι => 1) fun i => a i ^ k := by
  induction k with
  | zero => simpa only [pow_zero] using hasScale_const 1
  | succ k ih =>
    simpa only [pow_succ] using ((ih.mul (fun _ => zero_le_one) (fun _ => zero_le_one) ha).congr
      fun _ => one_mul 1)

private theorem HasScale.mul_one (ha : HasScale S (fun _ : ι => 1) a)
    (hb : HasScale S (fun _ : ι => 1) b) : HasScale S (fun _ : ι => 1) fun i => a i * b i :=
  (ha.mul (fun _ => zero_le_one) (fun _ => zero_le_one) hb).congr fun _ => one_mul 1

theorem HasScale.secondRest (ha : HasScale S (fun _ : ι => 1) a)
    (hb : HasScale S (fun _ : ι => 1) b) (n : ℕ) :
    HasScale S (fun _ : ι => 1) fun i => secondRest (a i) (b i) n := by
  induction n with
  | zero => exact hasScale_const 0
  | succ n ih =>
    exact ((hasScale_const _).mul_one (hb.pow_one n)).add (fun _ => zero_le_one) (ha.mul_one ih)

theorem HasScale.firstRest (ha : HasScale S (fun _ : ι => 1) a)
    (hb : HasScale S (fun _ : ι => 1) b) (n : ℕ) :
    HasScale S (fun _ : ι => 1) fun i => firstRest (a i) (b i) n := by
  induction n with
  | zero => exact hasScale_const 0
  | succ n ih => exact (ha.mul_one ih).add (fun _ => zero_le_one) (hb.pow_one n)

/-- The mean of a family is controlled by the square root of its scale. -/
theorem HasScale.mean (h : HasScale S t a) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, S.mean (a i) ^ 2 ≤ C * t i := by
  obtain ⟨C, hC, h1⟩ := h 1
  refine ⟨C, hC, fun i => (S.mean_sq_le _).trans ?_⟩
  have h2 := h1 i
  rwa [Nat.mul_one, _root_.pow_one] at h2

end System

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint
end
