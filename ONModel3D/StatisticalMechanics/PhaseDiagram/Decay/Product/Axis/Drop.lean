module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.Slab
import MaximalCorrelation.Bound

/-! Comparison of two axial values, continuity/prediction.md (6). The comparison of
two scales is summed over dyadic scales, where the bound for the maximal
correlation makes the supremum finite and the sum of the axial values is
absorbed instead of its logarithm. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis

open MeasureTheory ProbabilityTheory Finset
open QFTInfra.LatticeMaximalCorrelation (maximal_correlation_bound_explicit)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {φ : Spin N → ℝ} {T : Site → ℝ}

/-- Decay of a dyadic sequence from the comparison at doubling scales. -/
theorem dyadic_decay {C : ℝ} (hC : 0 ≤ C) : ∃ K : ℝ, 0 < K ∧ ∀ (a : ℕ → ℝ) (B : ℝ),
    (∀ k, 0 ≤ a k) → Antitone a → (∀ k, 2 ^ k * a k ≤ B) →
    (∀ k, 3 ≤ k → a (k - 3) ≤ 16 * a k →
      a k ≤ 2 * a (k + 2) + C / 2 ^ k * ∑ i ∈ range (k + 1), a i) →
    ∀ k, 2 ^ k * a k ≤ K * a 0 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (8 * C) (one_lt_two (α := ℝ))
  refine ⟨4 * (C * n + 4),by positivity,?_⟩
  intro a B ha hm hB hs
  let b (k : ℕ) := 2 ^ k * a k
  let M := ⨆ k, b k
  have hle (k : ℕ) : b k ≤ M := le_ciSup ⟨B,by rintro _ ⟨k,rfl⟩; exact hB k⟩ k
  have hM : 0 ≤ M := (mul_nonneg (by positivity) (ha 0)).trans (hle 0)
  have hS (k : ℕ) : ∑ i ∈ range k, a i ≤ n * a 0 + 2 * M / 2 ^ n := by
    have h1 : ∑ i ∈ range k, a i ≤ ∑ i ∈ range (n + k), a i :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun i _ _ => ha i
    have h2 := sum_le_card_nsmul (range n) a (a 0) fun i _ => hm (Nat.zero_le i)
    have h3 : ∑ i ∈ range k, a (n + i) ≤ ∑ i ∈ range k, M / 2 ^ n * (1 / 2) ^ i := by
      refine sum_le_sum fun i _ => ?_
      have h4 : 2 ^ (n + i) * a (n + i) ≤ M := hle (n + i)
      rw [one_div,inv_pow,← div_eq_mul_inv,div_div,← pow_add,le_div_iff₀' (by positivity)]
      exact h4
    have h5 := mul_le_mul_of_nonneg_left (sum_geometric_two_le k) (by positivity : 0 ≤ M / 2 ^ n)
    rw [← mul_sum] at h3
    rw [sum_range_add] at h1
    rw [card_range,nsmul_eq_mul] at h2
    rw [show 2 * M / 2 ^ n = M / 2 ^ n * 2 by ring]
    linarith only [h1,h2,h3,h5]
  have hCM : C * (2 * M / 2 ^ n) ≤ M / 4 := by
    rw [mul_div_assoc',div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hn.le hM]
  have hstep (k : ℕ) : b k ≤ 3 / 4 * M + (C * n + 4) * a 0 := by
    have h0 := ha 0
    have hCn : 0 ≤ C * n * a 0 := by positivity
    rcases lt_or_ge k 3 with hk | hk
    · have h1 : (2 : ℝ) ^ k ≤ 4 := (pow_le_pow_right₀ one_le_two (by omega : k ≤ 2)).trans_eq
        (by norm_num)
      have h2 : b k ≤ 4 * a 0 := mul_le_mul h1 (hm (Nat.zero_le k)) (ha k) (by norm_num)
      linarith only [h2,hM,hCn]
    · by_cases hg : a (k - 3) ≤ 16 * a k
      · have h1 := mul_le_mul_of_nonneg_left (hs k hk hg) (by positivity : (0 : ℝ) ≤ 2 ^ k)
        have h2 : (2 : ℝ) ^ k * (2 * a (k + 2) + C / 2 ^ k * ∑ i ∈ range (k + 1), a i) =
            1 / 2 * b (k + 2) + C * ∑ i ∈ range (k + 1), a i := by
          have h3 : (2 : ℝ) ^ k * (C / 2 ^ k) = C := mul_div_cancel₀ _ (by positivity)
          unfold b
          rw [pow_add]
          linear_combination (∑ i ∈ range (k + 1), a i) * h3
        rw [h2] at h1
        have h4 := mul_le_mul_of_nonneg_left (hS (k + 1)) hC
        change b k ≤ _ at h1
        linarith only [h1,h4,hCM,hle (k + 2),h0]
      · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [Nat.add_sub_cancel] at hg
        have h1 := mul_le_mul_of_nonneg_left (not_le.mp hg).le (by positivity : (0 : ℝ) ≤ 2 ^ m)
        have h2 : b (m + 3) = 1 / 2 * (2 ^ m * (16 * a (m + 3))) := by
          unfold b
          rw [pow_add]
          ring
        have h3 : 2 ^ m * a m ≤ M := hle m
        linarith only [h1,h2,h3,hM,hCn,h0]
  have hfin : M ≤ 3 / 4 * M + (C * n + 4) * a 0 := ciSup_le hstep
  intro k
  exact (hle k).trans (by linarith only [hfin])

namespace IsReading

/-- The maximal correlation of single sites decays at least inversely. -/
theorem inverse (h : IsReading ν φ T) (m : ℕ) : (m : ℝ) * T (axis m) ≤ 300 * T 0 := by
  have h0 := h.nonneg 0
  rcases lt_or_ge m 4 with hm | hm
  · have h1 : (m : ℝ) ≤ 4 := by exact_mod_cast hm.le
    have h2 : T (axis m) ≤ T 0 := by
      simpa [axis] using h.antitone (Nat.zero_le m)
    linarith only [mul_le_mul h1 h2 (h.nonneg _) (by norm_num),h0]
  · have hd : dist (axis m) 0 = (m : ℝ) := by
      rw [dist_zero_right,axis,Pi.norm_single,Int.norm_natCast]
    have hball (x : Site) : ({x} : Set Site) ⊆ Metric.closedBall x ((0 : ℕ) : ℝ) :=
      Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (by simp))
    have hv (x : Site) : variance (fun σ : SpinConfiguration N => φ (σ x)) ν.toMeasure = T 0 := by
      rw [← covariance_self (h.reading_continuous x).aemeasurable,h.pair,sub_self]
    have hb := maximal_correlation_bound_explicit (Spin N) ν.toMeasure h.positive (axis m) 0 0 0
      (by rw [hd]; simpa using (by exact_mod_cast hm : (4 : ℝ) ≤ m)) _ _
      ((h.site (axis m)).mono (hball _)) ((h.site 0).mono (hball _))
    rw [h.pair,hv,hv,hd,sub_zero,Real.sqrt_mul_self h0] at hb
    simp only [Nat.cast_zero,add_zero,mul_one,Real.sqrt_one] at hb
    have hp : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hc := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) hp.le
    refine hc.trans_eq ?_
    field_simp

/-- The axial values decay at least inversely from every scale on. -/
theorem ratio : ∃ C : ℝ, 0 < C ∧
    ∀ {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
      {φ : Spin N → ℝ} {T : Site → ℝ},
      IsReading ν φ T → ∀ r R : ℕ, 1 ≤ r → r ≤ R →
        T (axis R) ≤ C * ((r : ℝ) / R) * T (axis r) := by
  obtain ⟨C,hC,hcomp⟩ := compare
  obtain ⟨K,hK,hdec⟩ := dyadic_decay hC
  refine ⟨2 * K,by positivity,?_⟩
  intro N ν φ T h r R hr hrR
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  have hseq := hdec (fun k => T (axis (2 ^ k * r))) (300 * T 0) (fun k => h.nonneg _)
    (fun k l hkl => h.antitone (Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide) hkl)))
    (fun k => by
      have hi := h.inverse (2 ^ k * r)
      have h1 : (2 : ℝ) ^ k ≤ ((2 ^ k * r : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_mul_of_pos_right (2 ^ k) hr
      exact (mul_le_mul_of_nonneg_right h1 (h.nonneg _)).trans hi)
    (fun k hk hg => by
      have h1 := hcomp h r k hr (by omega) (by
        rwa [show 2 ^ k * r / 8 = 2 ^ (k - 3) * r by
          obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hk
          rw [Nat.add_sub_cancel,pow_add,show 2 ^ m * 2 ^ 3 * r = 8 * (2 ^ m * r) by ring]
          exact Nat.mul_div_cancel_left _ (by decide)])
      rwa [show 4 * (2 ^ k * r) = 2 ^ (k + 2) * r by ring] at h1)
  let k := Nat.log 2 (R / r)
  have hq : R / r ≠ 0 := (Nat.div_pos hrR hr).ne'
  have h1 : 2 ^ k * r ≤ R := (Nat.le_div_iff_mul_le hr).mp (Nat.pow_log_le_self 2 hq)
  have h2 : R < 2 ^ (k + 1) * r :=
    (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_pow_succ_log_self (by decide) (R / r))
  have h3 := hseq k
  simp only [pow_zero,one_mul] at h3
  have h4 : (R : ℝ) ≤ 2 * 2 ^ k * r := by
    have : (R : ℝ) < 2 ^ (k + 1) * r := by exact_mod_cast h2
    rw [pow_succ] at this
    linarith only [this]
  have h5 := h.nonneg (axis (2 ^ k * r))
  refine (h.antitone h1).trans ?_
  rw [show 2 * K * ((r : ℝ) / R) * T (axis r) = 2 * r * (K * T (axis r)) / R by ring,
    le_div_iff₀ hR0]
  calc
    T (axis (2 ^ k * r)) * R ≤ T (axis (2 ^ k * r)) * (2 * 2 ^ k * r) :=
      mul_le_mul_of_nonneg_left h4 h5
    _ = 2 * r * (2 ^ k * T (axis (2 ^ k * r))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

end IsReading
end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis
