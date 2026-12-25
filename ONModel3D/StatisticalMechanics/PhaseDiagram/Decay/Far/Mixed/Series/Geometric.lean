module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Series.Integral

/-! Uniform summation of the two series. After removing the appropriate
factorial the number of allocations is bounded by a geometric factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

variable {K R s t : ℝ} {k l : ℕ}

/-- Bounds for the series and for the remainder after its constant term. -/
theorem sum_tail {a : ℕ → ℝ} {x B r : ℝ} (ha : HasSum a x) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hr1 : r ≤ 1 / 2) (hb : ∀ n, |a n| ≤ B * r ^ n) :
    |x| ≤ 2 * B ∧ |x - a 0| ≤ 2 * B * r := by
  have hg : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num) using 1
    norm_num
  have h (n) : r ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hr hr1 _
  have h1 := ha.norm_le_of_bounded (hg.mul_right B) fun n => by
    rw [Real.norm_eq_abs, mul_comm _ B]
    exact (hb n).trans (mul_le_mul_of_nonneg_left (h n) hB)
  have h2 := (hasSum_nat_add_iff' 1).mpr ha
  rw [sum_range_one] at h2
  have h3 := h2.norm_le_of_bounded (hg.mul_right (B * r)) fun n => by
    rw [Real.norm_eq_abs]
    refine (hb (n + 1)).trans ?_
    rw [pow_succ', ← mul_assoc, mul_comm _ (B * r)]
    exact mul_le_mul_of_nonneg_left (h n) (by positivity)
  rw [Real.norm_eq_abs] at h1 h3
  exact ⟨h1, h3.trans_eq (mul_assoc _ _ _).symm⟩

theorem factorial_add_le (n m : ℕ) :
    ((n + m).factorial : ℝ) ≤ 2 ^ (n + m) * n.factorial * m.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := n + m) (k := n) (by omega)
  rw [Nat.add_sub_cancel_left] at h
  exact_mod_cast (h.symm.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.choose_le_two_pow _ _))))

/-- The terms controlling the additional inner magnetic pairs. -/
def budget (K R : ℝ) (k : ℕ) : ℝ := (k + 4).factorial * K ^ (k + 4) * R ^ k

theorem budget_nonneg (hK : 0 ≤ K) (hR : 0 ≤ R) (k : ℕ) : 0 ≤ budget K R k := by
  unfold budget; positivity

theorem budget_zero (K R : ℝ) : budget K R 0 = 24 * K ^ 4 := by
  norm_num [budget, Nat.factorial]

theorem budget_mono {A : ℝ} (hA : 0 ≤ A) (hAK : A ≤ K) (hR : 0 ≤ R) (k : ℕ) :
    budget A R k ≤ budget K R k := by
  unfold budget
  gcongr

theorem damp_term (hK : 0 ≤ K) (hR : 0 < R) (hs : 0 ≤ s) {x : ℝ}
    (hx : |x| ≤ budget K R k) :
    |(-(s / R)) ^ k / k.factorial * x| ≤ 24 * (2 * K) ^ 4 * (2 * K * s) ^ k := by
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg (by positivity : 0 ≤ s / R), Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  unfold budget
  calc _ ≤ (s / R) ^ k / k.factorial *
        (2 ^ (k + 4) * (k.factorial : ℝ) * (4 : ℕ).factorial * K ^ (k + 4) * R ^ k) := by
        gcongr
        exact factorial_add_le _ _
    _ = _ := by
        rw [div_pow, pow_add, pow_add, mul_pow, mul_pow,
          show ((4 : ℕ).factorial : ℝ) = 24 by norm_num [Nat.factorial]]
        field_simp
        ring

theorem cosine_term (hK : 0 < K) (hR : 0 < R) (ht : 0 < t) {x : ℝ}
    (hx : R ^ (2 * l + 2) * |x| ≤ ((2 * l + 2 + (k + 2)).factorial : ℝ) *
      (3 * K) ^ (2 * l + 2 + (k + 2)) * R ^ (k + 2)) :
    |coeff (t * R) l * x| ≤ budget (12 * K) R k / 2 * ((6 * K * t) ^ 2) ^ l := by
  rw [abs_mul, abs_coeff (by positivity)]
  set n := 2 * l + 2
  have hf := factorial_add_le n (k + 2)
  have h1 : (R ^ n * |x|) ≤ (2 ^ (n + (k + 2)) * n.factorial * (k + 2).factorial) *
      (3 * K) ^ (n + (k + 2)) * R ^ (k + 2) :=
    hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf (by positivity)) (by positivity))
  have h2 : (2:ℝ) * (k + 2).factorial * (6 * K) ^ (k + 4) * R ^ k ≤ budget (12 * K) R k / 2 := by
    have h3 : ((k + 2).factorial : ℝ) ≤ (k + 4).factorial := by
      exact_mod_cast Nat.factorial_le (show k + 2 ≤ k + 4 by omega)
    have h4 : (4:ℝ) ≤ 2 ^ (k + 4) := by
      exact (show (4:ℝ) ≤ 2 ^ 2 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [budget, show (12:ℝ) * K = 2 * (6 * K) by ring, mul_pow 2 (6 * K), le_div_iff₀ two_pos]
    calc _ = 4 * (k + 2).factorial * (6 * K) ^ (k + 4) * R ^ k := by ring
      _ ≤ 2 ^ (k + 4) * (k + 4).factorial * (6 * K) ^ (k + 4) * R ^ k := by gcongr
      _ = _ := by ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity))
  calc 2 * (t * R) ^ (2 * l) / n.factorial * |x| =
        (2 * t ^ (2 * l) / (n.factorial * R ^ 2)) * (R ^ n * |x|) := by
        rw [mul_pow, show R ^ n = R ^ (2 * l) * R ^ 2 from pow_add _ _ _]
        field_simp
    _ ≤ (2 * t ^ (2 * l) / (n.factorial * R ^ 2)) *
        (2 ^ (n + (k + 2)) * n.factorial * (k + 2).factorial *
          (3 * K) ^ (n + (k + 2)) * R ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by
        rw [mul_right_comm _ ((k + 2).factorial : ℝ) ((3 * K) ^ _),
          mul_right_comm _ (n.factorial : ℝ), ← mul_pow, show (2:ℝ) * (3 * K) = 6 * K by ring,
          show n + (k + 2) = k + 4 + 2 * l by simp only [n]; omega,
          pow_add (6 * K), pow_add R, ← pow_mul, mul_pow (6 * K) t]
        field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
