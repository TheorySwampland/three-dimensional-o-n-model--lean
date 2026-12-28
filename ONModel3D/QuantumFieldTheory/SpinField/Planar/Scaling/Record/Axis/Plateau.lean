module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Step
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Scale

/-! A local test for the strict exponents in terms of the dyadic
weight W. If it fails, a one-sided comparison gives arbitrarily late
long intervals throughout which the weight stays comparable to its
value at the right endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian
open IntegerCharge.Growth.History (State)

variable {ν : State}

theorem step_iff (hν : IsFreeBoundaryState betaChi ν) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop, c * Charge.mass ν (2^j) ≤ volumeWeight ν j) ↔
    (∃ k : ℕ, 0 < k ∧ ∀ᶠ i : ℕ in atTop, 2 * volumeWeight ν i ≤ volumeWeight ν (i+k)) := by
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨δ,A,hδ,hA,hg⟩ := charge_records hν hc h
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).rpow_const (.inr hδ.le)
    rw [Real.zero_rpow hδ.ne'] at ht
    have hu := ht.const_mul (250*A)
    rw [mul_zero] at hu
    obtain ⟨k,hk,hs⟩ := ((eventually_gt_atTop 0).and (hu.eventually_le_const hc)).exists
    refine ⟨k,hk,?_⟩
    filter_upwards [(tendsto_add_atTop_nat k).eventually h] with i hi
    have he := hg (i+k) (2^i) (one_le_pow₀ one_le_two)
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
    have heq : (2:ℝ)^i / 2^(i+k) = (1/2 : ℝ)^k := by
      rw [pow_add,← div_div,div_self (by positivity),div_pow,one_pow]
    rw [Nat.cast_pow,Nat.cast_two,Nat.cast_pow,Nat.cast_two,heq] at he
    refine le_trans ?_ hi
    calc
      _ ≤ 250 * Charge.mass ν (2^i) := by linarith only [weight_upper hν i]
      _ ≤ _ := (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 250)).trans
        ((le_of_eq (by ring : _ = 250*A * (((1/2:ℝ)^k)^δ) * Charge.mass ν (2^(i+k)))).trans
          (mul_le_mul_of_nonneg_right hs (Charge.mass_pos hν _).le))
  · rintro ⟨k,hk,h⟩
    have ht : ∀ᶠ i : ℕ in atTop, (1+1) * volumeWeight ν i ≤ volumeWeight ν (i+k) := by
      simpa only [one_add_one_eq_two] using h
    obtain ⟨c,hc,hc'⟩ := axis_of_step hν hk one_pos ht
    exact ⟨c,hc,Eventually.of_forall hc'⟩

/-- The starting indices can be made to diverge, with the interval
length fixed in advance at each stage. -/
theorem plateau (hν : IsFreeBoundaryState betaChi ν)
    (h : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ j : ℕ in atTop,
      c * Charge.mass ν (2^j) ≤ volumeWeight ν j)
    {M : ℝ} (hw : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ ∀ n i : ℕ, u n ≤ i → i ≤ u n + (n+1) →
      volumeWeight ν i ≤ M * volumeWeight ν (u n + (n+1)) ∧
      volumeWeight ν (u n + (n+1)) ≤ 2*M * volumeWeight ν i := by
  have hs (n : ℕ) : ∃ i ≥ n, volumeWeight ν (i + (n+1)) < 2 * volumeWeight ν i := by
    by_contra! he
    exact h ((step_iff hν).mpr ⟨n+1,Nat.succ_pos n,eventually_atTop.mpr ⟨n,he⟩⟩)
  choose u hu hv using hs
  refine ⟨u,tendsto_atTop_mono (f := id) hu tendsto_id,fun n i hi hj =>
    ⟨hw _ _ hj,(hv n).le.trans ?_⟩⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hw _ _ hi) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
