module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Reduce

/-!
# Repeated reductions at doubling radii

Every doubling improves the bound by a fixed factor below one. The changes
of the subtracted multiple form a geometric series. Stopping after finitely
many steps leaves one bounded multiple for each required accuracy.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε T B A : ℝ}

/-- The predictions of the symmetric bonds at one constant. -/
def MiddleBound (B : ℝ) (N : ℕ) : Prop :=
  ∀ ξ : Site, N ≤ reach ξ → ∀ (i : Fin 3) (k : ℕ), 8 * reach ξ ≤ k →
    (k : ℝ) ^ 2 * prediction (middle ξ i) k ≤ B

theorem change_multiple {ξ : Site} {N k : ℕ} (hb : MiddleBound B N) (hξ : N ≤ reach ξ)
    (hk : 8 * reach ξ ≤ k) (hB : 0 < B) (t t' : Point 2) {D : ℝ} (h : ∀ i, |t' i - t i| ≤ D) :
    (k : ℝ) ^ 2 * prediction (residual ν ξ t') k ≤
      (k : ℝ) ^ 2 * prediction (residual ν ξ t) k + 3 * D * B := by
  have he : residual ν ξ t' = residual ν ξ t - centered ξ (t' - t) := by
    rw [← residual_add, add_sub_cancel]
  have hs : (∑ i, |(t' - t) i|) ≤ 3 * D :=
    (Finset.sum_le_sum fun i _ => h i).trans_eq (by simp)
  rw [he]
  calc
    _ ≤ (k : ℝ) ^ 2 * (prediction (residual ν ξ t) k + prediction (centered ξ (t' - t)) k) :=
      mul_le_mul_of_nonneg_left (prediction_sub_le (residual_bounded ν ξ t)
        (centered_bounded ξ _) k) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add le_rfl ((centered_prediction (fun i => hb ξ hξ i k hk) _).trans
        (mul_le_mul_of_nonneg_right hs hB.le))

/-- The threshold fraction for which the change is paid by the excess power. -/
theorem exists_fraction (hε : 0 < ε) (D : ℝ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ D * u ^ ε ≤ 2 ^ (ε / 2) - 1 := by
  have hp : (0 : ℝ) < 2 ^ (ε / 2) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (half_pos hε))
  have h₀ : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (h₀.rpow_const (Or.inr hε.le)).const_mul D
  rw [Real.zero_rpow hε.ne', mul_zero] at h
  obtain ⟨u, hu, hu'⟩ := ((h.eventually_le_const hp).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact ⟨u, hu'.1, hu'.2.le, hu⟩

theorem envelope_step {ξ : Site} {N N' s : ℕ} (hε : 0 < ε) (hT : 0 < T) (hB : 0 < B)
    (hb : MiddleBound B N') (hξ' : N' ≤ reach ξ) (hr : 0 < reach ξ) {u : ℝ} (hu : 0 < u)
    (hu' : u ≤ 1) (hp : 3 * T * B * u ^ ε ≤ 2 ^ (ε / 2) - 1)
    (hN : ∀ s : ℕ, N * reach ξ ≤ s → ∀ (t : Point 2) (m : ℝ), 0 < m → Envelope ν ξ t ε m s →
      ∃ τ : Point 2, (∀ i, |τ i| ≤ T * m) ∧ ∀ k : ℕ, u * s ≤ k → k ≤ 2 * s →
        (k : ℝ) ^ 2 * prediction (residual ν ξ (t + τ)) k ≤ 2 ^ (-(ε / 2)) * m)
    (hs : N * reach ξ ≤ s) {t : Point 2} {m : ℝ} (hm : 0 < m) (hE : Envelope ν ξ t ε m s) :
    ∃ t' : Point 2, Envelope ν ξ t' ε (2 ^ (-(ε / 2)) * m) (2 * s) ∧
      ∀ i, |t' i - t i| ≤ T * m := by
  obtain ⟨τ, hτ, hk⟩ := hN s hs t m hm hE
  refine ⟨t + τ, ?_, fun i => by rw [Pi.add_apply, add_sub_cancel_left]; exact hτ i⟩
  intro k h₁ h₂
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hθ : (0 : ℝ) < 2 ^ (-(ε / 2)) := by positivity
  by_cases hc : u * s ≤ k
  · refine (hk k hc h₂).trans (le_mul_of_one_le_right (by positivity) ?_)
    refine Real.one_le_rpow ?_ hε.le
    rw [one_le_div hk₀]
    exact_mod_cast h₂
  rw [not_le] at hc
  have hs₀ : 0 < (s : ℝ) := by
    by_contra h
    have : (s : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [this, mul_zero] at hc
    exact hc.not_ge hk₀.le
  have hks : k ≤ s := by
    have h : (k : ℝ) ≤ s := hc.le.trans (mul_le_of_le_one_left hs₀.le hu')
    exact_mod_cast h
  have h₃ := change_multiple (ν := ν) hb hξ' (by omega : 8 * reach ξ ≤ k) hB t (t + τ)
    (D := T * m) fun i => by rw [Pi.add_apply, add_sub_cancel_left]; exact hτ i
  have hpow : 1 ≤ u ^ ε * ((s : ℝ) / k) ^ ε := by
    rw [← Real.mul_rpow hu.le (by positivity)]
    refine Real.one_le_rpow ?_ hε.le
    rw [mul_div_assoc', one_le_div hk₀]
    exact hc.le
  have hpay : 3 * (T * m) * B ≤ (2 ^ (ε / 2) - 1) * (m * ((s : ℝ) / k) ^ ε) := by
    calc
      _ = 3 * T * B * m * 1 := by ring
      _ ≤ 3 * T * B * m * (u ^ ε * ((s : ℝ) / k) ^ ε) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 3 * T * B * u ^ ε * (m * ((s : ℝ) / k) ^ ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
  have hdouble : 2 ^ (-(ε / 2)) * m * (((2 * s : ℕ) : ℝ) / k) ^ ε =
      2 ^ (ε / 2) * (m * ((s : ℝ) / k) ^ ε) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, Real.mul_rpow zero_le_two (by positivity)]
    have h : (2 : ℝ) ^ (-(ε / 2)) * 2 ^ ε = 2 ^ (ε / 2) := by
      rw [← Real.rpow_add zero_lt_two]
      congr 1
      ring
    rw [← h]
    ring
  rw [hdouble]
  linarith only [h₃, hE k h₁ hks, hpay]

/-- A sequence of multiples with geometric changes. -/
theorem multiples {ξ : Site} {θ m : ℝ} {s : ℕ}
    (h₀ : Envelope ν ξ 0 ε m s)
    (h : ∀ j : ℕ, ∀ t : Point 2, Envelope ν ξ t ε (m * θ ^ j) (2 ^ j * s) →
      ∃ t' : Point 2, Envelope ν ξ t' ε (m * θ ^ (j + 1)) (2 ^ (j + 1) * s) ∧
        ∀ i, |t' i - t i| ≤ T * (m * θ ^ j)) :
    ∃ t : ℕ → Point 2, t 0 = 0 ∧ (∀ j, Envelope ν ξ (t j) ε (m * θ ^ j) (2 ^ j * s)) ∧
      ∀ j i, |t (j + 1) i - t j i| ≤ T * (m * θ ^ j) := by
  choose! f hf hf' using h
  let t (j : ℕ) : Point 2 := Nat.rec 0 (fun j x => f j x) j
  have ht : ∀ j, Envelope ν ξ (t j) ε (m * θ ^ j) (2 ^ j * s) := by
    intro j
    induction j with
    | zero =>
      change Envelope ν ξ 0 ε (m * θ ^ 0) (2 ^ 0 * s)
      simpa only [pow_zero, mul_one, one_mul] using h₀
    | succ j ih => exact hf j (t j) ih
  exact ⟨t, rfl, ht, fun j i => hf' j (t j) (ht j) i⟩

theorem geometric_change {t : ℕ → ℝ} {D θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) (hD : 0 ≤ D)
    (h : ∀ j, |t (j + 1) - t j| ≤ D * θ ^ j) {i j : ℕ} (hij : i ≤ j) :
    |t i - t j| ≤ D / (1 - θ) * θ ^ i := by
  have hp : 0 < 1 - θ := sub_pos.mpr hθ'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hc : |t (i + d) - t i| ≤ D / (1 - θ) * θ ^ i * (1 - θ ^ d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have ih' := ih (Nat.le_add_right i d)
      have hh := h (i + d)
      have ht : |t (i + (d + 1)) - t i| ≤ |t (i + d + 1) - t (i + d)| + |t (i + d) - t i| := by
        simpa only [add_assoc] using abs_sub_le (t (i + d + 1)) (t (i + d)) (t i)
      refine ht.trans ((add_le_add hh ih').trans (le_of_eq ?_))
      rw [pow_add, pow_succ]
      field_simp
      ring
  rw [abs_sub_comm]
  exact hc.trans (mul_le_of_le_one_right (by positivity)
    (by linarith only [pow_pos hθ d]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
