module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Gram

/-! The quadratic exponent bound on all positive multiples of a finite
integer charge. In particular the fourth charge costs at most the sixteenth
power of the first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {I E : Type} [Fintype I] [Fintype E] {A : E → ℝ}

def fourier (q : E → Charge I) (A : E → ℝ) (p : Charge I) : ℝ :=
  coefficient q A p / partition q A 1

theorem fourier_eq (q : E → Charge I) (A : E → ℝ) (p : Charge I) :
    fourier q A p = angleAverage q A 1 (realTest p 1) := by
  simp only [fourier,coefficient,angleAverage,realTest,ContinuousMap.coe_mk,mul_one]

theorem fourier_one (q : E → Charge I) (A : E → ℝ) : fourier q A 1 = 1 := by
  rw [fourier,coefficient_one,div_self (partition_pos _ _ _).ne']

theorem gram_diagonal (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (p : Charge I) :
    ReflectionKernel.integral (product I) 1 (feature q A A 1) (feature q A A 1)
      (realTest p 1) (realTest p 1) = partition q A 1 * coefficient q A p := by
  simpa only [one_mul,div_one,coefficient_one] using gram_entry q ha 1 p

theorem coefficient_nonneg (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (p : Charge I) :
    0 ≤ coefficient q A p := by
  have h := ReflectionKernel.integral_nonneg (product I) zero_le_one
    (feature q A A 1) (realTest p 1)
  rw [gram_diagonal q ha p] at h
  exact nonneg_of_mul_nonneg_right h (partition_pos _ _ _)

theorem fourier_nonneg (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (p : Charge I) :
    0 ≤ fourier q A p :=
  div_nonneg (coefficient_nonneg q ha p) (partition_pos _ _ _).le

theorem fourier_pair_le (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (p r : Charge I) :
    fourier q A p ^ 2 * fourier q A r ^ 2 ≤ fourier q A (p*r) * fourier q A (r/p) := by
  have h := ReflectionKernel.integral_sq_le (product I) zero_le_one (feature q A A 1)
    (realTest (p*r) 1) (realTest (r/p) 1)
  rw [gram_entry q ha,gram_diagonal q ha,gram_diagonal q ha] at h
  have hz := partition_pos q A 1
  unfold fourier
  field_simp
  linarith only [h]

private theorem ratio_step {c : ℕ → ℝ} (h0 : c 0 = 1) (hc : ∀ n, 0 ≤ c n)
    (hh : ∀ n, c 1 ^ 2 * c (n+1) ^ 2 ≤ c (n+2) * c n) (n : ℕ) :
    c n * c 1 ^ (2*n+1) ≤ c (n+1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rcases (hc (n+1)).eq_or_lt with h | h
    · rw [← h,zero_mul]
      exact hc _
    apply le_of_mul_le_mul_left _ h
    calc
      _ = (c 1 ^ 2 * c (n+1) ^ 2) * c 1 ^ (2*n+1) := by
        rw [show 2*(n+1)+1 = 2+(2*n+1) by omega,pow_add]
        ring
      _ ≤ c (n+2) * c n * c 1 ^ (2*n+1) :=
        mul_le_mul_of_nonneg_right (hh n) (pow_nonneg (hc 1) _)
      _ ≤ _ := by
        rw [mul_assoc,mul_comm (c (n+1)) (c (n+1+1))]
        exact mul_le_mul_of_nonneg_left ih (hc _)

theorem fourier_power_le (q : E → Charge I) (ha : ∀ e, 0 ≤ A e) (p : Charge I) (n : ℕ) :
    fourier q A p ^ (n^2) ≤ fourier q A (p^n) := by
  let c := fun k : ℕ => fourier q A (p^k)
  have hc (k) : 0 ≤ c k := fourier_nonneg _ ha _
  have h0 : c 0 = 1 := by simp [c,fourier_one]
  have h1 : c 1 = fourier q A p := by simp [c]
  have hh (k) : c 1 ^ 2 * c (k+1) ^ 2 ≤ c (k+2) * c k := by
    rw [h1]
    have h := fourier_pair_le q ha p (p^(k+1))
    rw [← pow_succ' p (k+1),pow_succ p k,mul_div_cancel_right] at h
    exact h
  rw [← h1]
  change _ ≤ c n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [show (n+1)^2 = n^2 + (2*n+1) by ring,pow_add]
    exact (mul_le_mul_of_nonneg_right ih (pow_nonneg (hc 1) _)).trans (ratio_step h0 hc hh n)

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
