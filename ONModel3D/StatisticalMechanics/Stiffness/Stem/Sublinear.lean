module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Clipped
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Blend
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Magnetization
import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Closed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The mean free distance grows slower than the length, uniformly over all
translation-invariant Gibbs states and all internal directions. The bound at
one length is an open condition, and it passes to all large lengths by
subadditivity, continuity/stem.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter MeasureTheory PhaseDiagram
open Color (amplitude)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}

/-- The mean of a clipped distance depends continuously on the direction and the state. -/
theorem continuous_mean_clipped (β K : ℝ) (Λ : Finset Site) (x y : Site) :
    Continuous fun q : SpinSpace N × ProbabilityMeasure (SpinConfiguration N) =>
      ∫ σ, clipped β K Λ (amplitude q.1 σ) x y ∂q.2.toMeasure := by
  have h : Continuous fun q : SpinSpace N × SpinConfiguration N => clipped β K Λ (amplitude q.1 q.2) x y := by
    refine (continuous_clipped β K Λ x y).comp (continuous_pi fun z => ?_)
    exact (continuous_fst.inner ((continuous_spin N z).comp continuous_snd)).abs
  exact ExternalField.continuous_integral_joint ⟨_, h⟩

/-- An upper bound of the mean free distance at one length is stable. -/
theorem eventually_mileage_lt (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsGibbsState β ν) (hp : ‖p‖ = 1)
    (k : Fin 3) (n : ℕ) {c : ℝ} (hc : mileage β ν p k n < c) :
    ∀ᶠ q : SpinSpace N × ProbabilityMeasure (SpinConfiguration N) in 𝓝 (p, ν),
      ‖q.1‖ = 1 → IsGibbsState β q.2 → mileage β q.2 q.1 k n < c := by
  obtain ⟨D, hD, hsq⟩ := exists_distance_sq (N := N) hN hβ
  set δ := c - mileage β ν p k n with hδ
  have hδ0 : 0 < δ := sub_pos.mpr hc
  let K := 2 * (D * (n + 1) ^ 2 + 1) / δ
  have hK : 0 < K := by positivity
  obtain ⟨Λ, hΛ⟩ := exists_clip hN hβ hν hp k n hK.le (half_pos hδ0)
  filter_upwards [(continuous_mean_clipped β K Λ 0 (Pi.single k (n : ℤ))).continuousAt.eventually_lt_const
    hΛ] with q hq hq1 hq2
  have h1 := (hsq q.2 hq2 q.1 hq1 0 k n).2
  simp only [zero_add] at h1
  have h2 := mileage_le_clipped hN hβ hq2 hq1 k n hK Λ h1
  have h3 : D * (n + 1) ^ 2 / K ≤ δ / 2 := by
    rw [div_le_iff₀ hK]
    have h4 : δ / 2 * K = D * (n + 1) ^ 2 + 1 := by
      simp only [K]
      field_simp
    rw [h4]
    exact le_add_of_nonneg_right zero_le_one
  linarith only [h2, h3, hq, hδ]

/-- The bound at one length gives the bound at all large lengths. -/
theorem mileage_le_of_length (hN : 2 ≤ N.val) (hβ : 0 < β) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ (ν : ProbabilityMeasure (SpinConfiguration N)), IsGibbsState β ν → ∀ p : SpinSpace N,
      ‖p‖ = 1 → ∀ (k : Fin 3) (n : ℕ), mileage β ν p k n ≤ M * (n + 1))
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (hp : ‖p‖ = 1) (k : Fin 3) {m n : ℕ}
    (hm : 1 ≤ m) {ε : ℝ} (hε : 0 ≤ ε) (h : mileage β ν p k m ≤ ε * m) (hn : M * m ≤ ε * n) :
    mileage β ν p k n ≤ 2 * ε * n := by
  have h1 := (subadditive_mileage hN hβ hg ht hp k).apply_mul_add_le (n / m) m (n % m)
  rw [Nat.div_add_mod'] at h1
  have h2 := hb ν hg p hp k (n % m)
  have h3 : ((n % m : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast Nat.mod_lt n hm
  have h4 : ((n / m : ℕ) : ℝ) * m ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
  have h5 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (n / m))
  have h6 := mul_le_mul_of_nonneg_left h4 hε
  have h7 := mul_le_mul_of_nonneg_left h3 hM
  linarith only [h1, h2, h5, h6, h7, hn]

/-- The free distance grows slower than the length, uniformly in the state and the direction. -/
theorem isSublinear (hN : 2 ≤ N.val) (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β) :
    IsSublinear N β := by
  intro ε hε
  obtain ⟨M, hM, hb⟩ := exists_mileage_le (N := N) hN hβ
  let 𝒦 : Set (SpinSpace N × ProbabilityMeasure (SpinConfiguration N)) :=
    Metric.sphere 0 1 ×ˢ {ν | IsTranslationInvariant ν ∧ IsGibbsState β ν}
  have hK : IsCompact 𝒦 := (isCompact_sphere 0 1).prod (isCompact_stationary_gibbs N β)
  have key (k : Fin 3) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ q ∈ 𝒦, mileage β q.2 q.1 k n ≤ ε * n := by
    refine hK.induction_on (p := fun s => ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ q ∈ s,
      mileage β q.2 q.1 k n ≤ ε * n) ⟨0, fun _ _ q hq => hq.elim⟩ (fun s t hst ⟨n₀, h⟩ =>
        ⟨n₀, fun n hn q hq => h n hn q (hst hq)⟩) (fun s t ⟨n₀, h⟩ ⟨n₁, h'⟩ =>
          ⟨max n₀ n₁, fun n hn q hq => hq.elim (h n ((le_max_left _ _).trans hn) q)
            (h' n ((le_max_right _ _).trans hn) q)⟩) fun q hq => ?_
    have hq1 : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.mp hq.1
    obtain ⟨m, hm1, hm2⟩ := (((tendsto_mileage hN hβ hm hq.2.1 hq.2.2 hq1 k).eventually_lt_const
      (half_pos hε)).and (eventually_ge_atTop 1)).exists
    have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm2
    rw [div_lt_iff₀ hm0] at hm1
    have h1 := eventually_mileage_lt hN hβ hq.2.2 hq1 k m hm1
    refine ⟨{r ∈ 𝒦 | mileage β r.2 r.1 k m < ε / 2 * m}, ?_, ⌈2 * M * m / ε⌉₊, fun n hn r hr => ?_⟩
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with r hr1 hr2
      exact ⟨hr1, hr2 (mem_sphere_zero_iff_norm.mp hr1.1) hr1.2.2⟩
    · have h2 : M * m ≤ ε / 2 * n := by
        have h3 := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr hn)
        rw [div_le_iff₀ hε] at h3
        linarith only [h3]
      have h4 := mileage_le_of_length hN hβ hM hb hr.1.2.1 hr.1.2.2
        (mem_sphere_zero_iff_norm.mp hr.1.1) k hm2 (half_pos hε).le hr.2.le h2
      linarith only [h4]
  choose n₀ h using key
  refine ⟨Finset.univ.sup n₀, fun n hn π ht hg p i hp => ⟨(memLp_axis hN hβ hg hp i n).integrable
    one_le_two, ?_⟩⟩
  exact h i n ((Finset.le_sup (Finset.mem_univ i)).trans hn) (p, π)
    ⟨mem_sphere_zero_iff_norm.mpr hp, ht, hg⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
