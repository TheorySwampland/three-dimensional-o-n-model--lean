module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six.Union

/-! The original collar tail suffices for twelve endpoint choices.
Grouping the endpoints into four triples saves the same geometric
ratio as for four pairs, including the small component counts. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six

open StatisticalMechanics Filter MeasureTheory Stress.Fixed.Gap
open Arm (BondState)
open Arm.Band (count mass_nonneg)
open scoped Classical

variable {A : Finset Site} {s L : ℕ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {C δ : ℝ}

private theorem triple_le (k : ℕ) : (k:ℝ)^3 ≤ 4^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 2
    · interval_cases k <;> norm_num
    have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast not_lt.mp hk
    have hx : (↑(k+1:ℕ):ℝ) ≤ 3/2 * (k:ℝ) := by push_cast; linarith
    calc
      _ ≤ (3/2 * (k:ℝ))^3 := pow_le_pow_left₀ (by positivity) hx _
      _ = (3/2:ℝ)^3 * (k:ℝ)^3 := mul_pow ..
      _ ≤ 4 * 4^k := mul_le_mul (by norm_num) ih (by positivity) (by norm_num)
      _ = _ := (pow_succ' ..).symm

theorem toll_le (k : ℕ) : toll k ≤ 512 ^ k := by
  rw [toll, show 12 = 3*(4:ℕ) by decide,pow_mul]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (triple_le k) 4)
    (by positivity : (0:ℝ) ≤ 2^k)).trans_eq ?_
  rw [← pow_mul,mul_comm k 4,pow_mul,← mul_pow]
  norm_num

theorem weighted (h : Arm.Band.Tail μ A s L C) (hC : 0 ≤ C) :
    (∑ ρ : BondState A, toll (count s L ρ) * Arm.Band.mass μ s L ρ) ≤ 2 * C := by
  let N := (Finset.univ : Finset (BondState A)).sup (count s L) + 1
  have hn (ρ : BondState A) (_ : ρ ∈ Finset.univ) : count s L ρ ∈ Finset.range N :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := count s L) (Finset.mem_univ ρ)))
  rw [← Finset.sum_fiberwise_of_maps_to (g := count s L) hn, mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_geometric_two_le N) hC)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have he : (∑ ρ : BondState A with count s L ρ = k, Arm.Band.mass μ s L ρ) ≤
      C * (1 / 1024 : ℝ) ^ k := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ρ _ _ => mass_nonneg μ s L ρ)).trans (h k)
    intro ρ hρ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hρ).2.ge⟩
  refine le_trans (Finset.sum_le_sum (g := fun ρ => (512 : ℝ) ^ k * Arm.Band.mass μ s L ρ)
    (fun ρ hρ => mul_le_mul_of_nonneg_right
      ((toll_le _).trans_eq (congrArg ((512 : ℝ) ^ ·) (Finset.mem_filter.mp hρ).2))
      (mass_nonneg μ s L ρ))) ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [mul_left_comm, ← mul_pow]
  norm_num

open Classical in
theorem PairEstimate.of_tail (h : PairEstimate μ A s L δ)
    (ht : Arm.Band.Tail μ A s L C) (hC : 0 ≤ C) (hs : 1 ≤ s) (hL : 64 * s ≤ L) :
    (∑ ω : BondState A with BadSix s L ω, Arm.Band.weight μ ω) ≤ 2 * C * δ ^ 6 := by
  classical
  exact (h.bound hs hL).trans (mul_le_mul_of_nonneg_right (weighted ht hC) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six
