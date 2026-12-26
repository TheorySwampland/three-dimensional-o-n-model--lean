module

public import ONModel3D.StatisticalMechanics.Susceptibility.Accumulate.Step

/-! Dyadic summation of the reciprocal differences. For an exponent of
at least one the proposed upper bound halves at each doubling, so one
may telescope by subtracting the entire remaining bound at each step. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Accumulate

open Filter
open QuantumFieldTheory.SpinField.NonGaussian.Threshold (boxSum_tendsto free_at_chi)
open Moment (X)
open scoped Topology

variable {A D : ℝ} {r : ℕ}

theorem halve (hD : 0 < D) (hA : 1 ≤ A) (hr : 1 ≤ r) :
    2*D / ((2*r : ℕ) : ℝ)^A ≤ D / (r:ℝ)^A := by
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have h₂ : 2 ≤ (2:ℝ)^A := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hA
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow zero_le_two hp.le,
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm 2 D, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (by positivity)) hD.le

theorem telescope {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hD : 0 < D) (hA : 1 ≤ A) (hr : 1 ≤ r)
    (hs : ∀ n : ℕ, r ≤ n → u n - u (2*n) ≤ D / (n:ℝ)^A) :
    u r ≤ 2*D / (r:ℝ)^A := by
  let v (n : ℕ) := u n - 2*D / (n:ℝ)^A
  have hm (n : ℕ) (hn : r ≤ n) : v n ≤ v (2*n) := by
    have h := halve hD hA (hr.trans hn)
    unfold v
    rw [mul_div_assoc]
    linarith only [h, hs n hn]
  have hk (k : ℕ) : v r ≤ v (2^k * r) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact ih.trans (hm _ (Nat.le_mul_of_pos_left _ (by positivity)))
  have ht : Tendsto (fun k : ℕ => 2^k * r) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun k =>
      Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hr)) tendsto_id
  apply sub_nonpos.mp
  exact ge_of_tendsto' (hu.comp ht) fun k => (hk k).trans (sub_le_self _ (by positivity))

theorem at_multiples (he : Mask.Envelope) (hA : 1 < A) (hA' : A < 3/2) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop, (X (3*r))⁻¹ ≤ D / (r:ℝ)^A := by
  obtain ⟨D,hD,hd⟩ := difference he hA'
  obtain ⟨m,hm⟩ := eventually_atTop.mp hd
  have ht : Tendsto (fun r : ℕ => 3*r) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => Nat.le_mul_of_pos_left n (by decide)) tendsto_id
  have hu : Tendsto (fun r => (X (3*r))⁻¹) atTop (𝓝 0) :=
    ((boxSum_tendsto free_at_chi).comp ht).inv_tendsto_atTop
  refine ⟨2*D, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 1] with r hmr hr
  exact telescope hu hD hA.le hr fun n hn => hm n (hmr.trans hn)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Accumulate
