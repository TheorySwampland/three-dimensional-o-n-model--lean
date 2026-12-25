module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight.Remainder
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Factorial.Basic

/-! Polynomials close to an imaginary exponential in the units of an even polynomial of small
rate, and at two further points, for lemma five of decay-vanish.md, section five. The frequency
is reached in steps below the rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight

open Finset Complex Polynomial

/-- The even part of the exponential series of rate `c`, up to the order `2 * J`. -/
def series (c : ℝ) (J : ℕ) (x : ℝ) : ℝ := ∑ p ∈ range (J + 1), (c * x) ^ (2 * p) / (2 * p).factorial

theorem series_nonneg (c : ℝ) (J : ℕ) (x : ℝ) : 0 ≤ series c J x :=
  sum_nonneg fun p _ => div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _)

theorem series_mono (c : ℝ) {J K : ℕ} (h : J ≤ K) (x : ℝ) : series c J x ≤ series c K x :=
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun p _ _ =>
    div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _)

theorem term_le (c : ℝ) (J : ℕ) (x : ℝ) : (c * x) ^ (2 * J) / (2 * J).factorial ≤ series c J x :=
  single_le_sum (f := fun p => (c * x) ^ (2 * p) / (2 * p).factorial)
    (fun p _ => div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _))
    (mem_range.mpr (Nat.lt_succ_self J))

variable {c : ℝ} {E : Finset ℂ} {f g : ℂ → ℂ}

/-- The function is close to a polynomial on the real line and at the points of `E`. -/
def Close (c : ℝ) (E : Finset ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (p : ℂ[X]) (J : ℕ), (∀ x : ℝ, ‖f x - p.eval (x : ℂ)‖ ≤ ε * series c J x) ∧
    ∀ z ∈ E, ‖f z - p.eval z‖ ≤ ε

theorem Close.add (hf : Close c E f) (hg : Close c E g) : Close c E fun z => f z + g z := by
  intro ε hε
  obtain ⟨p, J, h1, h2⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨q, K, h3, h4⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨p + q, max J K, fun x => ?_, fun z hz => ?_⟩
  · rw [eval_add, add_sub_add_comm]
    have h5 := series_mono c (le_max_left J K) x
    have h6 := series_mono c (le_max_right J K) x
    refine (norm_add_le _ _).trans ?_
    nlinarith [h1 x, h3 x]
  · rw [eval_add, add_sub_add_comm]
    refine (norm_add_le _ _).trans ?_
    linarith [h2 z hz, h4 z hz]

theorem Close.const_mul (a : ℂ) (hf : Close c E f) : Close c E fun z => a * f z := by
  intro ε hε
  have ha : 0 < ‖a‖ + 1 := by positivity
  obtain ⟨p, J, h1, h2⟩ := hf (ε / (‖a‖ + 1)) (by positivity)
  have h3 : ‖a‖ * (ε / (‖a‖ + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ ha]
    nlinarith [norm_nonneg a]
  refine ⟨C a * p, J, fun x => ?_, fun z hz => ?_⟩
  · rw [eval_mul, eval_C, ← mul_sub, norm_mul]
    calc _ ≤ ‖a‖ * (ε / (‖a‖ + 1) * series c J x) := mul_le_mul_of_nonneg_left (h1 x) (norm_nonneg a)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h3 (series_nonneg _ _ _)
  · rw [eval_mul, eval_C, ← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left (h2 z hz) (norm_nonneg a)).trans h3

theorem Close.sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i ∈ s, Close c E (f i)) :
    Close c E fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    exact ⟨0, 0, fun x => by simpa using mul_nonneg hε.le (series_nonneg c 0 x), by simp [hε.le]⟩
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The wave of frequency `ξ` with a power. -/
def wave (ξ : ℝ) (j : ℕ) (z : ℂ) : ℂ := z ^ j * exp (ξ * z * I)

/-- One step in the frequency. -/
theorem wave_step (hc : 0 < c) {ξ h : ℝ} (hh : |h| < c) (hw : ∀ j, Close c E (wave ξ j)) (j : ℕ) :
    Close c E (wave (ξ + h) j) := by
  have hsplit (n : ℕ) (z : ℂ) : wave (ξ + h) j z = ∑ m ∈ range n, (h * I) ^ m / m.factorial *
      wave ξ (j + m) z + wave ξ j z * remainder n (h * z * I) := by
    have h1 : wave (ξ + h) j z = wave ξ j z * exp (h * z * I) := by
      rw [wave, wave, mul_assoc (z ^ j), ← exp_add]
      push_cast
      ring_nf
    have h2 : exp (h * z * I) = ∑ m ∈ range n, (h * z * I) ^ m / m.factorial + remainder n (h * z * I) := by
      rw [remainder]; ring
    rw [h1, h2, mul_add, mul_sum]
    refine congrArg (· + _) (sum_congr rfl fun m _ => ?_)
    rw [wave, wave, pow_add]
    ring
  intro ε hε
  -- the remainder is small on the line and at the points
  obtain ⟨n, J, hn1, hn2⟩ : ∃ n J : ℕ, (∀ x : ℝ, ‖wave ξ j x * remainder n (h * x * I)‖ ≤
      ε / 2 * series c J x) ∧ ∀ z ∈ E, ‖wave ξ j z * remainder n (h * z * I)‖ ≤ ε / 2 := by
    set r := (|h| + c) / 2 / c with hr
    have hr0 : 0 < r := by positivity
    have hr1 : r < 1 := (div_lt_one hc).mpr (by linarith)
    have hrh : |h| ≤ r * c := by rw [hr, div_mul_cancel₀ _ hc.ne']; linarith
    have hk : Filter.Tendsto (fun k : ℕ => 2 * (k + j)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun k => (by omega : k ≤ 2 * (k + j))) Filter.tendsto_id
    have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one j
      (show |r| < 1 by rwa [abs_of_pos hr0])).comp hk
    have hE : ∀ᶠ k : ℕ in Filter.atTop, ∀ z ∈ E,
        ‖wave ξ j z * remainder (2 * k + j) (h * z * I)‖ ≤ ε / 2 := by
      refine (Filter.eventually_all_finset E).mpr fun z _ => ?_
      have h1 := ((remainder_tendsto (h * z * I)).comp (Filter.tendsto_atTop_mono
        (fun k : ℕ => (by omega : k ≤ 2 * k + j)) Filter.tendsto_id)).const_mul (wave ξ j z)
      rw [mul_zero] at h1
      have h2 := h1.norm
      rw [norm_zero] at h2
      exact (h2.eventually (gt_mem_nhds (half_pos hε))).mono fun k hk => hk.le
    obtain ⟨k, hk1, hk2⟩ := ((hlim.eventually (gt_mem_nhds
      (by positivity : 0 < ε / 2 * (r * c) ^ j))).and hE).exists
    refine ⟨2 * k + j, k + j, fun x => ?_, hk2⟩
    have h1 : ‖wave ξ j x‖ = |x| ^ j := by
      rw [wave, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, ← ofReal_mul, norm_exp_ofReal_mul_I,
        mul_one]
    have h2 : ‖remainder (2 * k + j) (h * x * I)‖ ≤ (|h| * |x|) ^ (2 * k + j) / (2 * k + j).factorial := by
      rw [← ofReal_mul, ← abs_mul]
      exact remainder_le _ _
    have h3 : (((2 * k + j) + j).factorial : ℝ) ≤ (2 * k + j).factorial * ((2 * (k + j) : ℕ) : ℝ) ^ j := by
      have := Nat.mul_le_mul_left (2 * k + j).factorial (Nat.ascFactorial_le_pow_add (2 * k + j) j)
      rw [Nat.factorial_mul_ascFactorial] at this
      rw [show 2 * (k + j) = 2 * k + j + j by ring]
      exact_mod_cast this
    have h4 := term_le c (k + j) x
    rw [norm_mul, h1]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left h4 (half_pos hε).le))
    have h5 : (c * x) ^ (2 * (k + j)) = c ^ (2 * k + j) * c ^ j * (|x| ^ (2 * k + j) * |x| ^ j) := by
      rw [← (even_two_mul (k + j)).pow_abs, abs_mul, abs_of_pos hc, mul_pow, ← pow_add, ← pow_add]
      ring_nf
    have hf1 : (0 : ℝ) < (2 * k + j).factorial := by positivity
    have hf2 : (0 : ℝ) < (2 * (k + j)).factorial := by positivity
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hf1 hf2, h5, mul_pow]
    have h6 : (((2 * (k + j)).factorial : ℕ) : ℝ) ≤ (2 * k + j).factorial * ((2 * (k + j) : ℕ) : ℝ) ^ j := by
      rw [show 2 * k + j + j = 2 * (k + j) by ring] at h3
      exact h3
    have h7 : |h| ^ (2 * k + j) ≤ (r * c) ^ (2 * k + j) := pow_le_pow_left₀ (abs_nonneg h) hrh _
    have h8 : ((2 * (k + j) : ℕ) : ℝ) ^ j * r ^ (2 * (k + j)) ≤ ε / 2 * (r * c) ^ j := hk1.le
    have hX : 0 ≤ |x| ^ (2 * k + j) * |x| ^ j := by positivity
    have h9 : |h| ^ (2 * k + j) * ((2 * (k + j) : ℕ) : ℝ) ^ j ≤ ε / 2 * (c ^ (2 * k + j) * c ^ j) := by
      have h10 : 0 < r ^ j := by positivity
      refine le_of_mul_le_mul_right ?_ h10
      calc |h| ^ (2 * k + j) * ((2 * (k + j) : ℕ) : ℝ) ^ j * r ^ j ≤
            (r * c) ^ (2 * k + j) * ((2 * (k + j) : ℕ) : ℝ) ^ j * r ^ j := by gcongr
        _ = c ^ (2 * k + j) * (((2 * (k + j) : ℕ) : ℝ) ^ j * r ^ (2 * (k + j))) := by
            rw [mul_pow, show 2 * (k + j) = (2 * k + j) + j by ring, pow_add r]; ring
        _ ≤ c ^ (2 * k + j) * (ε / 2 * (r * c) ^ j) := by gcongr
        _ = _ := by rw [mul_pow]; ring
    calc |x| ^ j * (|h| ^ (2 * k + j) * |x| ^ (2 * k + j)) * ((2 * (k + j)).factorial : ℕ) ≤
          |x| ^ j * (|h| ^ (2 * k + j) * |x| ^ (2 * k + j)) *
            ((2 * k + j).factorial * ((2 * (k + j) : ℕ) : ℝ) ^ j) := by gcongr
      _ = |h| ^ (2 * k + j) * ((2 * (k + j) : ℕ) : ℝ) ^ j * (|x| ^ (2 * k + j) * |x| ^ j) *
            (2 * k + j).factorial := by ring
      _ ≤ ε / 2 * (c ^ (2 * k + j) * c ^ j) * (|x| ^ (2 * k + j) * |x| ^ j) *
            (2 * k + j).factorial := by gcongr
      _ = _ := by ring
  obtain ⟨p, K, h1, h2⟩ := Close.sum (c := c) (E := E) (range n)
    (fun m _ => (hw (j + m)).const_mul ((h * I) ^ m / m.factorial)) (ε / 2) (half_pos hε)
  refine ⟨p, max J K, fun x => ?_, fun z hz => ?_⟩
  · have h5 := series_mono c (le_max_left J K) x
    have h6 := series_mono c (le_max_right J K) x
    rw [hsplit n, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    nlinarith [h1 x, hn1 x]
  · rw [hsplit n, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    linarith [h2 z hz, hn2 z hz]

theorem close_wave (hc : 0 < c) (ξ : ℝ) (j : ℕ) : Close c E (wave ξ j) := by
  have h0 : ∀ j, Close c E (wave 0 j) := fun j ε hε => by
    refine ⟨X ^ j, 0, fun x => ?_, fun z _ => ?_⟩
    · simpa [wave] using mul_nonneg hε.le (series_nonneg c 0 x)
    · simpa [wave] using hε.le
  obtain ⟨n, hn⟩ := exists_nat_gt (|ξ| / c)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hh : |ξ / n| < c := by
    rw [abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
    rwa [div_lt_iff₀ hc, mul_comm] at hn
  have key : ∀ k : ℕ, ∀ j, Close c E (wave (k * (ξ / n)) j) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      intro j
      have h1 := wave_step hc hh ih j
      have h2 : ((k + 1 : ℕ) : ℝ) * (ξ / n) = k * (ξ / n) + ξ / n := by push_cast; ring
      rwa [h2]
  have h1 := key n j
  rwa [mul_div_cancel₀ _ hn0.ne'] at h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight
end
