module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Growth
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Moment
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Tactic

/-! Concentration of the amplitudes. High powers of `r² exp (-r²)` select fixed
absolute amplitudes, which removes the Gaussian average of
dimer-hit/color-wick.md, lines 331–352. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Function MeasureTheory Filter Set
open scoped Topology

/-- Powers of a function with maximum one select its maximal set. -/
theorem eventually_peak_le {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [μ.IsOpenPosMeasure] {c g : α → ℝ}
    (hc : Continuous c) (hc0 : ∀ r, 0 ≤ c r) (hc1 : ∀ r, c r ≤ 1) {p : α} (hp : c p = 1)
    (hg0 : ∀ r, 0 ≤ g r)
    (hsep : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ ∀ r, ε ≤ g r → c r ≤ δ) {n₀ : ℕ}
    (hi : ∀ n, n₀ ≤ n → Integrable (fun r => c r ^ n) μ)
    (hig : ∀ n, n₀ ≤ n → Integrable (fun r => c r ^ n * g r) μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∫ r, c r ^ n * g r ∂μ ≤ ε * ∫ r, c r ^ n ∂μ := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := hsep (ε / 2) (half_pos hε)
  let δ' := (δ + 1) / 2
  have hδ' : δ < δ' := by simp only [δ']; linarith
  have hδ'1 : δ' < 1 := by simp only [δ']; linarith
  have hδ'0 : 0 < δ' := hδ0.trans_lt hδ'
  let k (r : α) : ℝ := c r ^ n₀ * max (c r - δ') 0
  have hk0 (r) : 0 ≤ k r := mul_nonneg (pow_nonneg (hc0 r) _) (le_max_right _ _)
  have hkc : Continuous k := (hc.pow n₀).mul ((hc.sub continuous_const).max continuous_const)
  have hk1 (r) : k r ≤ c r ^ n₀ := by
    refine mul_le_of_le_one_right (pow_nonneg (hc0 r) _) (max_le ?_ zero_le_one)
    linarith [hc1 r]
  have hki : Integrable k μ := (hi n₀ le_rfl).mono' hkc.aestronglyMeasurable
    (.of_forall fun r => by rw [Real.norm_eq_abs, abs_of_nonneg (hk0 r)]; exact hk1 r)
  have hK : 0 < ∫ r, k r ∂μ := by
    refine integral_pos_of_integrable_nonneg_ne_zero (x := p) hkc hki hk0 ?_
    have : 0 < 1 - δ' := by linarith
    simp only [k, hp, one_pow, one_mul]
    exact (lt_max_of_lt_left this).ne'
  set K := ∫ r, k r ∂μ
  set M := ∫ r, c r ^ n₀ * g r ∂μ
  have hlow (m : ℕ) : δ' ^ m * K ≤ ∫ r, c r ^ (n₀ + m) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hki.const_mul _) (hi _ (Nat.le_add_right _ _)) fun r => ?_
    change δ' ^ m * k r ≤ c r ^ (n₀ + m)
    rcases le_total (c r) δ' with h | h
    · have : k r = 0 := by simp only [k, max_eq_right (sub_nonpos.mpr h), mul_zero]
      rw [this, mul_zero]
      exact pow_nonneg (hc0 r) _
    · rw [pow_add, mul_comm]
      exact mul_le_mul (hk1 r) (pow_le_pow_left₀ hδ'0.le h m) (by positivity)
        (pow_nonneg (hc0 r) _)
  have hup (m : ℕ) : ∫ r, c r ^ (n₀ + m) * g r ∂μ ≤
      ε / 2 * ∫ r, c r ^ (n₀ + m) ∂μ + δ ^ m * M := by
    have hn : n₀ ≤ n₀ + m := Nat.le_add_right _ _
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi _ hn).const_mul _) ((hig n₀ le_rfl).const_mul _)]
    refine integral_mono (hig _ hn) (((hi _ hn).const_mul _).add ((hig n₀ le_rfl).const_mul _))
      fun r => ?_
    change c r ^ (n₀ + m) * g r ≤ ε / 2 * c r ^ (n₀ + m) + δ ^ m * (c r ^ n₀ * g r)
    have h1 : 0 ≤ c r ^ (n₀ + m) := pow_nonneg (hc0 r) _
    have h2 : 0 ≤ c r ^ n₀ * g r := mul_nonneg (pow_nonneg (hc0 r) _) (hg0 r)
    rcases lt_or_ge (g r) (ε / 2) with h | h
    · have h3 := mul_le_mul_of_nonneg_left h.le h1
      have h4 : 0 ≤ δ ^ m * (c r ^ n₀ * g r) := by positivity
      linarith
    · have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hc0 r) (hδ r h) m) h2
      have h4 : c r ^ (n₀ + m) * g r = c r ^ m * (c r ^ n₀ * g r) := by rw [pow_add]; ring
      rw [h4]
      have h5 : 0 ≤ ε / 2 * c r ^ (n₀ + m) := by positivity
      linarith
  have hlim : Tendsto (fun m : ℕ => (δ / δ') ^ m * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hδ0 hδ'0.le)
      ((div_lt_one hδ'0).mpr hδ')).mul_const M
  have hev : ∀ᶠ m : ℕ in atTop, (δ / δ') ^ m * M < ε / 2 * K :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev
  filter_upwards [eventually_ge_atTop (n₀ + m₀)] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_of_add_le_left hn)
  have hm := hm₀ m (by omega)
  have h1 : δ ^ m * M ≤ ε / 2 * (δ' ^ m * K) := by
    rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hm
    linarith
  have h2 := mul_le_mul_of_nonneg_left (hlow m) (half_pos hε).le
  linarith [hup m]

variable {V : Type*} [Fintype V] {ρ : V → ℝ}

/-- One factor of the peak. -/
def cap (u : ℝ) : ℝ := u * Real.exp (1 - u)

theorem cap_le_one (u : ℝ) : cap u ≤ 1 := by
  have h := Real.add_one_le_exp (u - 1)
  rw [cap, show 1 - u = -(u - 1) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_one (Real.exp_pos _)]
  linarith

theorem eq_one_of_cap (u : ℝ) (h : 1 ≤ cap u) : u = 1 := by
  by_contra hu
  have h1 := Real.add_one_lt_exp (sub_ne_zero.mpr hu)
  rw [cap, show 1 - u = -(u - 1) by ring, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _)] at h
  linarith

theorem exists_cap_lt : ∃ M : ℝ, ∀ u, M ≤ u → cap u < 1 / 2 := by
  have h : Tendsto (fun u : ℝ => Real.exp 1 * (u ^ 1 * Real.exp (-u))) atTop (𝓝 (Real.exp 1 * 0)) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul _
  rw [mul_zero] at h
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2)))
  refine ⟨M, fun u hu => ?_⟩
  have := hM u hu
  rw [cap, sub_eq_add_neg, Real.exp_add]
  linarith

/-- The peak at absolute amplitudes `ρ`. -/
def peak (ρ r : V → ℝ) : ℝ := ∏ x, cap (r x ^ 2 / ρ x ^ 2)

theorem continuous_peak (ρ : V → ℝ) : Continuous (peak ρ) := by
  unfold peak cap
  fun_prop

theorem cap_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ cap u := mul_nonneg hu (Real.exp_pos _).le

theorem peak_nonneg (ρ r : V → ℝ) : 0 ≤ peak ρ r :=
  Finset.prod_nonneg fun _ _ => cap_nonneg (by positivity)

theorem peak_le_cap (ρ r : V → ℝ) (x : V) : peak ρ r ≤ cap (r x ^ 2 / ρ x ^ 2) := by
  classical
  rw [peak, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
  exact mul_le_of_le_one_right (cap_nonneg (by positivity))
    (Finset.prod_le_one₀ (fun _ _ => cap_nonneg (by positivity)) fun _ _ => cap_le_one _)

theorem peak_le_one (ρ r : V → ℝ) : peak ρ r ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => cap_nonneg (by positivity)) fun _ _ => cap_le_one _

theorem peak_self (hρ : ∀ x, 0 < ρ x) : peak ρ ρ = 1 := by
  refine Finset.prod_eq_one fun x _ => ?_
  rw [div_self (pow_ne_zero 2 (hρ x).ne'), cap]
  simp

/-- Away from the maximal set the peak is bounded away from one. -/
theorem peak_separated (hρ : ∀ x, 0 < ρ x) {g : (V → ℝ) → ℝ} (hg : Continuous g)
    (hz : ∀ r : V → ℝ, (∀ x, r x ^ 2 = ρ x ^ 2) → g r = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧ ∀ r, ε ≤ g r → peak ρ r ≤ δ := by
  obtain ⟨M, hM⟩ := exists_cap_lt
  let A : Set (V → ℝ) := {r | ε ≤ g r ∧ 1 / 2 ≤ peak ρ r}
  have hA : IsCompact A := by
    have hcl : IsClosed A := (isClosed_le continuous_const hg).inter
      (isClosed_le continuous_const (continuous_peak ρ))
    have hK : IsCompact (Set.pi univ fun x => Icc (-(M * ρ x ^ 2 + 1)) (M * ρ x ^ 2 + 1)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine hK.of_isClosed_subset hcl fun r hr x _ => ?_
    have h1 : r x ^ 2 / ρ x ^ 2 < M := by
      by_contra h
      have h2 := hM _ (not_lt.mp h)
      linarith [hr.2, peak_le_cap ρ r x]
    rw [div_lt_iff₀ (by have := hρ x; positivity)] at h1
    rw [mem_Icc, ← abs_le]
    nlinarith [sq_abs (r x), sq_nonneg (|r x| - 1), abs_nonneg (r x)]
  rcases A.eq_empty_or_nonempty with he | hne
  · refine ⟨1 / 2, by norm_num, by norm_num, fun r hr => ?_⟩
    by_contra h
    exact (he ▸ (⟨hr, (not_le.mp h).le⟩ : r ∈ A) : r ∈ (∅ : Set (V → ℝ)))
  · obtain ⟨r₀, hr₀, hmax⟩ := hA.exists_isMaxOn hne (continuous_peak ρ).continuousOn
    have h1 : peak ρ r₀ < 1 := by
      refine lt_of_le_of_ne (peak_le_one ρ r₀) fun h => ?_
      have h2 := hz r₀ fun x => by
        have h3 := eq_one_of_cap _ (h.symm.le.trans (peak_le_cap ρ r₀ x))
        rwa [div_eq_one_iff_eq (pow_ne_zero 2 (hρ x).ne')] at h3
      have := hr₀.1
      linarith
    refine ⟨max (1 / 2) (peak ρ r₀), le_max_of_le_left (by norm_num),
      max_lt (by norm_num) h1, fun r hr => ?_⟩
    rcases le_total (peak ρ r) (1 / 2) with h | h
    · exact le_max_of_le_left h
    · exact le_max_of_le_right (hmax (⟨hr, h⟩ : r ∈ A))

/-- The quadratic factors with a Gaussian are a power of the peak. -/
theorem peak_pow (hρ : ∀ x, 0 < ρ x) (n : ℕ) : ∃ k : ℝ, 0 < k ∧ ∀ r : V → ℝ,
    peak ρ r ^ n = k * (bell (fun x => -(2 * n / ρ x ^ 2)) r * ∏ x, (r x ^ 2) ^ n) := by
  refine ⟨∏ x, (Real.exp 1 / ρ x ^ 2) ^ n, Finset.prod_pos fun x _ => by
    have := hρ x; positivity, fun r => ?_⟩
  rw [bell, Real.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, peak,
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun x _ => ?_
  have h1 : Real.exp (-(2 * n / ρ x ^ 2) * r x ^ 2 / 2) = Real.exp (-(r x ^ 2 / ρ x ^ 2)) ^ n := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  rw [h1, cap, sub_eq_add_neg, Real.exp_add, ← mul_pow, ← mul_pow]
  congr 1
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
