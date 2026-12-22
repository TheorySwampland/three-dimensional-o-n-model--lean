module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The endpoint comparison of `spectrum/transfer.md` (3). The loss
for shifting a distant endpoint by a multiple of R is independent of
the distance of the endpoint. Only R has an axial lower estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward

open MeasureTheory Threshold
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {g : ℕ → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {a : ℝ} {R s : ℕ}

/-- Adjacent ratios increase, including across the two midpoint parities. -/
theorem quotient_mono (hp : ∀ n, 0 < g n)
    (hm : ∀ n, g (n + 1) ^ 2 ≤ g n * g (n + 2)) :
    Monotone fun n => g (n + 1) / g n := by
  apply monotone_nat_of_le_succ
  intro n
  rw [div_le_div_iff₀ (hp _) (hp _), ← sq, mul_comm (g (n + 1 + 1))]
  exact hm n

theorem shift_mono (hp : ∀ n, 0 < g n)
    (hm : ∀ n, g (n + 1) ^ 2 ≤ g n * g (n + 2)) (d : ℕ) :
    Monotone fun n => g (n + d) / g n := by
  apply monotone_nat_of_le_succ
  intro n
  have h := quotient_mono hp hm (Nat.le_add_right n d)
  rw [div_le_div_iff₀ (hp _) (hp _)] at h ⊢
  rwa [add_right_comm n 1 d, mul_comm (g (n + d))]

/-- Propagate the assumed lower bound from R to any fixed multiple.
No positive jump condition is required at R. -/
theorem multiple_lower (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < a) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℕ, 0 < R → Even R → a * boxDensity ν R ≤ axial ν R →
      c * boxDensity ν R ≤ axial ν (L * R) := by
  have hC := pointDecayConstant_pos
  obtain ⟨c,hc,h⟩ := propagate_lower (axial_nonneg hν) (axial_antitone hν)
    (axial_logConvex hν) ha (b := pointDecayConstant * (2 : ℝ)^3) (by positivity) (L * 2)
  refine ⟨c,hc,?_⟩
  rintro _ hR ⟨r,rfl⟩ hl
  rw [← two_mul] at hR hl ⊢
  have hu := axial_upper_of_le_mul hν (M := 2) (by omega : 0 < r)
    (show r ≤ 2 * r by omega) le_rfl
  rw [← mul_assoc]
  exact h r _ (boxDensity_pos hν hR) (by simpa only [Nat.cast_two,boxDensity] using hu) hl

/-- A uniform comparison for all right endpoints. In particular the same
constant works after the outer multiplier is fixed arbitrarily large. -/
theorem shift_lower (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < a) (L : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ R : ℕ, 0 < R → Even R → a * boxDensity ν R ≤ axial ν R →
      ∀ s : ℕ, R ≤ s → d * axial ν s ≤ axial ν (s + L * R) := by
  obtain ⟨c,hc,h⟩ := multiple_lower hν ha (L + 1)
  have hC := pointDecayConstant_pos
  refine ⟨c / pointDecayConstant,by positivity,fun R hR he hl s hs => ?_⟩
  apply (le_div_iff₀ (axial_pos hν s)).mp
  refine le_trans ?_ (shift_mono (axial_pos hν) (fun n => axial_logConvex hν n 1)
    (L * R) hs)
  rw [le_div_iff₀ (axial_pos hν R)]
  calc
    _ ≤ c / pointDecayConstant * (pointDecayConstant * boxSum ν R / (R : ℝ)^3) :=
      mul_le_mul_of_nonneg_left (axial_upper hν hR) (by positivity)
    _ = c * boxDensity ν R := by rw [boxDensity]; field_simp
    _ ≤ _ := by rw [add_comm, ← Nat.succ_mul]; exact h R hR he hl

/-- Convert the premise in `Long.Range.Outward` to the local density
normalization before choosing any outer multiplier. -/
theorem density_of_start {K : ℝ} (hK : 0 < K) {i : ℕ}
    (h : boxSum ν (2 ^ i) ≤ K * ((2 : ℝ)^i)^3 * axial ν (2 ^ i)) :
    K⁻¹ * boxDensity ν (2 ^ i) ≤ axial ν (2 ^ i) := by
  rw [boxDensity,Nat.cast_pow,Nat.cast_two,inv_mul_le_iff₀ hK,
    div_le_iff₀ (by positivity),mul_right_comm K]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward
