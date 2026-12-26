module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Oscillation

/-! A criterion for local convergence in square mean. The kernels need
only be bounded, with bounded mass on small balls, locally in the output
variable. The input is truncated on a larger compact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory Metric Filter Set
open scoped Pointwise Topology

variable {ι : Type} [Fintype ι] {f g : (ι → ℝ) → ℝ}

theorem localSq_of_continuous (hf : Continuous f) : LocalSq f :=
  ⟨hf.measurable,(hf.pow 2).locallyIntegrable⟩

theorem LocalSq.sub (hf : LocalSq f) (hg : LocalSq g) : LocalSq (fun x => f x - g x) := by
  refine ⟨hf.measurable.sub hg.measurable,locallyIntegrable_iff.mpr fun K hK => ?_⟩
  exact ((hf.memLp hK).sub (hg.memLp hK)).integrable_sq

theorem LocalSq.integrable_weight (hf : LocalSq f) (hg : Continuous g) (hk : HasCompactSupport g) :
    Integrable (fun x => g x * f x^2) :=
  hf.sq.integrable_smul_left_of_hasCompactSupport hg hk

def Vanishes (e : ℕ → (ι → ℝ) → ℝ) : Prop :=
  ∀ p : (ι → ℝ) → ℝ, Continuous p → HasCompactSupport p → (∀ x, 0 ≤ p x) →
    Tendsto (fun n => ∫ x, p x * e n x ^ 2) atTop (𝓝 0)

private theorem localized_bound (hf : LocalSq f) {K : Set (ι → ℝ)} (hk : IsCompact K)
    {n : ℕ} (hn : region ι n ⊆ ball 0 1) {x : ι → ℝ} (hx : x ∈ K)
    {w : (ι → ℝ) → ℝ} (hw : Continuous w) {C : ℝ}
    (hb : ∀ z ∈ region ι n, |w z| ≤ C / size ι n) (hz : ∀ z ∉ region ι n, w z = 0) :
    (∫ z, (f (x-z) - f x) * w z)^2 ≤
      C^2 * oscillation ((K + closedBall 0 1).indicator f) n x := by
  let U := K + closedBall (0 : ι → ℝ) 1
  have hu : IsCompact U := hk.add (isCompact_closedBall _ _)
  have ht : x ∈ U := by
    simpa using (add_mem_add hx (mem_closedBall_self (x := (0 : ι → ℝ)) zero_le_one))
  refine le_trans (le_of_eq ?_) (square_kernel_le (hf.truncate hu) n x hw hb hz)
  refine congrArg (· ^ 2) (integral_congr_ae (ae_of_all _ fun z => ?_))
  dsimp only
  by_cases h : z ∈ region ι n
  · have ht' : x-z ∈ U := by
      rw [sub_eq_add_neg]
      exact add_mem_add hx (by simpa using ball_subset_closedBall (hn h))
    rw [indicator_of_mem ht', indicator_of_mem ht]
  · rw [hz z h, mul_zero, mul_zero]

theorem vanishes_of_kernel (hf : LocalSq f) {e : ℕ → (ι → ℝ) → ℝ} (he : ∀ n, LocalSq (e n))
    (hk : ∀ K : Set (ι → ℝ), IsCompact K → ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ K,
      ∃ w : (ι → ℝ) → ℝ, Continuous w ∧ (∀ z ∈ region ι n, |w z| ≤ C / size ι n) ∧
        (∀ z ∉ region ι n, w z = 0) ∧ e n x = ∫ z, (f (x-z) - f x) * w z) :
    Vanishes e := by
  intro p hp hs hn
  let K := tsupport p
  let U := K + closedBall (0 : ι → ℝ) 1
  have hu : IsCompact U := hs.isCompact.add (isCompact_closedBall _ _)
  have ht := hf.truncate hu
  have hm := hf.measurable.indicator hu.measurableSet
  obtain ⟨C,hc⟩ := hk K hs.isCompact
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hp
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hl := (oscillation_zero ht hm).const_mul (M * C^2)
  rw [mul_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun n => integral_nonneg fun x => mul_nonneg (hn x) (sq_nonneg _)) ?_
  filter_upwards [hc,region_small ι zero_lt_one] with n h1 h2
  rw [← integral_const_mul]
  refine integral_mono ((he n).integrable_weight hp hs)
    ((integrable_oscillation ht hm n).const_mul _) fun x => ?_
  by_cases hx : x ∈ K
  · obtain ⟨w,hw,hb,hz,hy⟩ := h1 x hx
    rw [hy, mul_assoc]
    exact mul_le_mul ((le_abs_self _).trans (hM x)) (localized_bound hf hs.isCompact h2 hx hw hb hz)
      (sq_nonneg _) h0
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    exact mul_nonneg (mul_nonneg h0 (sq_nonneg _)) (oscillation_nonneg _ _ _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end
