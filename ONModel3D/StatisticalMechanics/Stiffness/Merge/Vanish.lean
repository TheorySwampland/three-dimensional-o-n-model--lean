module

public import ONModel3D.StatisticalMechanics.Stiffness.Merge.Bulk
import Mathlib.Analysis.SpecificLimits.Basic

/-! The rate is at most the stiffness at low frequencies, and the stiffness is
about half of the rate at a larger rotation. Both therefore vanish at large
scales for at least four spin components, continuity/charge-sum.md,
equation (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Merge

open FixedCenter.Large FixedCenter.Large.Charge Filter
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

/-- For small rotations the rate is at most the stiffness at some low
transverse frequency, up to a small error. The frequency may depend on the
rotation. -/
def PressureBound (β : ℝ) (i j : Fin N) : Prop :=
  ∀ Q : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[>] (0:ℝ),
    ∃ q ≥ Q, bulkRate β i j t ≤ bulkStiffness β i j q + δ

theorem tendsto_error (C : ℝ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    Tendsto (fun q : ℕ => C / (ε^2 * (q * η)^2)) atTop (𝓝 0) := by
  have h : Tendsto (fun q : ℕ => ε^2 * ((q:ℝ) * η)^2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hη)).const_mul_atTop (by positivity)
  exact h.const_div_atTop C

/-- The stiffness at all low frequencies is at most five eighths of the rate
at a fixed rotation, up to a small error. -/
theorem eventually_bulkStiffness_le (hN : 4 ≤ N.val) (hβ : 0 ≤ β) (hij : i ≠ j) {η δ : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ q in atTop, bulkStiffness β i j q ≤ 5 / 8 * bulkRate β i j η + δ := by
  filter_upwards [(tendsto_error (mergeConstant 2 β) hη (by norm_num : (0:ℝ) < 1/4)).eventually
    (gt_mem_nhds hδ), eventually_ge_atTop 1] with q hq hq1
  have h := two_bulkStiffness_le hN hβ hij hq1 hη hη1 (by norm_num : (0:ℝ) < 1/4) le_rfl
  linarith only [h, hq, hδ]

theorem exists_bulkRate_le (hN : 4 ≤ N.val) (hβ : 0 ≤ β) (hij : i ≠ j)
    (h : PressureBound β i j) (n : ℕ) : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
      ∀ t, 0 < t → t ≤ t₀ → bulkRate β i j t ≤ (3 / 4)^n * (2 * β + 1) := by
  induction n with
  | zero =>
    refine ⟨1, one_pos, le_rfl, fun t ht ht1 => ?_⟩
    rw [pow_zero, one_mul]
    exact ((rateBounded hβ hij).bulk_le ht ht1).trans (le_add_of_nonneg_right zero_le_one)
  | succ n ih =>
    obtain ⟨η, hη, hη1, hr⟩ := ih
    let c := (3 / 4 : ℝ)^n * (2 * β + 1)
    have hc : 0 < c := by positivity
    obtain ⟨Q, hQ⟩ := eventually_atTop.mp
      (eventually_bulkStiffness_le hN hβ hij hη hη1 (by positivity : 0 < c / 16))
    obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (h Q (c / 16) (by positivity))
    refine ⟨min u 1, lt_min hu one_pos, min_le_right _ _, fun t ht ht1 => ?_⟩
    obtain ⟨q, hq, hb⟩ := hs ⟨ht, ht1.trans (min_le_left _ _)⟩
    have h1 := hQ q hq
    have h2 : bulkRate β i j η ≤ c := hr η hη le_rfl
    calc
      _ ≤ 3 / 4 * c := by linarith only [hb, h1, h2]
      _ = _ := by unfold c; ring

/-- The rate of one plane vanishes for small rotations. -/
theorem tendsto_bulkRate (hN : 4 ≤ N.val) (hβ : 0 ≤ β) (hij : i ≠ j)
    (h : PressureBound β i j) : Tendsto (bulkRate β i j) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
    exact ha.trans_le ((rateBounded hβ hij).bulk_nonneg ht.1 ht.2)
  · have hp : Tendsto (fun n : ℕ => (3 / 4 : ℝ)^n * (2 * β + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num :
        (3 / 4 : ℝ) < 1)).mul_const (2 * β + 1)
    obtain ⟨n, hn⟩ := (hp.eventually (gt_mem_nhds ha)).exists
    obtain ⟨t₀, h0, _, hr⟩ := exists_bulkRate_le hN hβ hij h n
    filter_upwards [Ioc_mem_nhdsGT h0] with t ht
    exact (hr t ht.1 ht.2).trans_lt hn

/-- The stiffness vanishes at low transverse frequencies. -/
theorem tendsto_bulkStiffness (hN : 4 ≤ N.val) (hβ : 0 ≤ β) (hij : i ≠ j)
    (h : PressureBound β i j) : Tendsto (bulkStiffness β i j) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun q =>
    ha.trans_le (bulkStiffness_nonneg hβ hij q), fun a ha => ?_⟩
  obtain ⟨η, hr, hη⟩ := (((tendsto_bulkRate hN hβ hij h).eventually
    (gt_mem_nhds (half_pos ha))).and (Ioc_mem_nhdsGT one_pos)).exists
  filter_upwards [eventually_bulkStiffness_le hN hβ hij hη.1 hη.2 (half_pos ha)] with q hq
  linarith only [hq, hr, ha]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Merge
end
