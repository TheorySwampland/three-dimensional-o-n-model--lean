module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Expand
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Growth

/-! Multiplying a wall estimate by its exact magnetic normalization
costs a fixed constant at the chosen wall ratio. Rounding the inner
separation down can only decrease that cost. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing

open Filter Direction QuantumFieldTheory.SpinField
open NonGaussian.Threshold (axial axial_pos)
open scoped Topology

variable {ν : Law} {β C α r : ℝ} {N s J : ℕ} [NonGaussian.IsBoundaryPhase β]

theorem unit_pos (hν : IsFreeBoundaryState β ν) (s : ℕ) : 0 < unit ν s :=
  Real.sqrt_pos.mpr (axial_pos hν s)

private theorem cancellation (hν : IsFreeBoundaryState β ν) (ha : α^2 = axial ν N)
    (hN : 1 ≤ N) (hr : 0 < r) (hs : (s:ℝ) ≤ r*N) (o : Bool) :
    |factor ν s α r o| * Direction.weight ν o s N ≤ 1 := by
  have hus := unit_pos hν s
  have huN := unit_pos hν N
  have habs : |α| = unit ν N := by rw [unit,← ha,Real.sqrt_sq_eq_abs]
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  unfold factor
  rw [abs_mul, abs_div, abs_of_pos hus, habs]
  change _ * ((if o then (s:ℝ)/N else 1) * (unit ν N / unit ν s)) ≤ _
  rw [mul_mul_mul_comm,div_mul_div_cancel₀ huN.ne',div_self hus.ne', mul_one]
  cases o
  · simp
  simp only [ite_true,abs_of_pos (inv_pos.mpr hr)]
  exact (inv_mul_le_iff₀ hr).mpr (by rw [mul_one]; exact (div_le_iff₀ hN').mpr hs)

private theorem ratio_le (hJ : 1 ≤ J) (hN : J ≤ N) :
    (N:ℝ)/(N/J:ℕ) ≤ 2*J := by
  have h : 1 ≤ N/J := (Nat.le_div_iff_mul_le hJ).mpr (by simpa using hN)
  rw [div_le_iff₀ (Nat.cast_pos.mpr h : 0 < ((N/J:ℕ):ℝ))]
  have hl : N < J + J * (N / J) := by
    have := Nat.mod_add_div N J
    have := Nat.mod_lt N hJ
    omega
  have he := Nat.le_mul_of_pos_right J h
  exact_mod_cast (show N ≤ 2 * J * (N / J) by rw [mul_assoc]; omega)

theorem bounded_price (hν : IsFreeBoundaryState β ν) (hg : Growth ν C) (ha : α^2 = axial ν N)
    (hJ : 1 ≤ J) (hN : J ≤ N) (hr : 0 < r) (hs : (s:ℝ) ≤ r*N) (o : Bool) :
    |factor ν s α r o| * Direction.weight ν o s (N/J) ≤ C * (2*J:ℝ)^(7/4:ℝ) := by
  have ht : 1 ≤ N/J := (Nat.le_div_iff_mul_le hJ).mpr (by simpa using hN)
  have hc := hg.pos
  refine (mul_le_mul_of_nonneg_left
    (hg.bound o s _ _ ht (Nat.div_le_self N J)) (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_of_le_one_right (by positivity)
    (cancellation hν ha (hJ.trans hN) hr hs o)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (ratio_le hJ hN) (by norm_num)) hc.le

/-- A vanishing normalized prediction suffices at any fixed wall ratio. -/
theorem price_limit {ι : Type*} {l : Filter ι} {o : Bool}
    {r α H : ι → ℝ} {R s : ι → ℕ}
    (hν : IsFreeBoundaryState β ν) (hg : Growth ν C) (hJ : 1 ≤ J)
    (h : ∀ᶠ i in l, J ≤ R i ∧ 0 < s i ∧ 0 < r i ∧ (s i:ℝ) ≤ r i*R i ∧
      α i ^ 2 = axial ν (R i) ∧ 0 ≤ H i)
    (ht : Tendsto (fun i => H i / Direction.weight ν o (s i) (R i/J)) l (𝓝 0)) :
    Tendsto (fun i => |factor ν (s i) (α i) (r i) o| * H i) l (𝓝 0) := by
  have hz := ht.const_mul (C*(2*J:ℝ)^(7/4:ℝ))
  rw [mul_zero] at hz
  refine squeeze_zero' (h.mono fun i hi => mul_nonneg (abs_nonneg _) hi.2.2.2.2.2) ?_ hz
  filter_upwards [h] with i hi
  obtain ⟨hR,hs,hr,hs',ha,hH⟩ := hi
  have hw := weight_pos hν o hs (show 0 < R i/J from
    (Nat.le_div_iff_mul_le hJ).mpr (by simpa using hR))
  calc
    _ = |factor ν (s i) (α i) (r i) o| * Direction.weight ν o (s i) (R i/J) *
        (H i / Direction.weight ν o (s i) (R i/J)) := by
          rw [mul_assoc, mul_div_cancel₀ _ hw.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (bounded_price hν hg ha hJ hR hr hs' o)
      (div_nonneg hH hw.le)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing
