module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Bound
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic.Local

/-! Local convergence in square mean of the regularization and of the
commutator, together with the resulting convergence against tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic

open MeasureTheory Metric Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {f p : (ι → ℝ) → ℝ} {A : ι → (ι → ℝ) → ℝ}

theorem smooth_localSq (hf : LocalSq f) (n : ℕ) : LocalSq (conv f (core ι n)) :=
  localSq_of_continuous (smooth_conv hf.locallyIntegrable (smooth_core ι n) (compact_core ι n)).continuous

theorem conv_sub_eq (hf : LocalSq f) (n : ℕ) (x : ι → ℝ) :
    conv f (core ι n) x - f x = ∫ z, (f (x-z) - f x) * core ι n z := by
  rw [← integral_sub_left_eq_self (fun z => (f (x-z) - f x) * core ι n z) volume x]
  simp only [sub_sub_cancel, sub_mul]
  have hg := (smooth_core ι n).continuous
  have hk := compact_core ι n
  have hi := conv_integrable hf.locallyIntegrable hg hk x
  have hj : Integrable (fun z => core ι n (x-z)) := (hg.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
    (compact_reflect hk x)
  rw [integral_sub hi (hj.const_mul _),
    integral_const_mul, integral_sub_left_eq_self, integral_core, mul_one, conv]

theorem vanishes_conv (hf : LocalSq f) :
    Vanishes (fun n x => conv f (core ι n) x - f x) := by
  refine vanishes_of_kernel hf (fun n => (smooth_localSq hf n).sub hf) fun _ _ =>
    ⟨2 ^ Module.finrank ℝ (ι → ℝ),Eventually.of_forall fun n x _ =>
      ⟨core ι n,(smooth_core ι n).continuous,fun z _ => core_bound n z,?_,conv_sub_eq hf n x⟩⟩
  intro z hz
  rw [← core_tsupport] at hz
  exact image_eq_zero_of_notMem_tsupport hz

theorem vanishes_error [DecidableEq ι] (ha : ∀ i, ContDiff ℝ 1 (A i)) (hf : LocalSq f) (i : ι) :
    Vanishes (fun n => error A f (core ι n) i) := by
  refine vanishes_of_kernel hf (fun n => localSq_of_continuous (continuous_error ha
    hf.locallyIntegrable (smooth_core ι n) (compact_core ι n) i)) fun K hK => ?_
  obtain ⟨C,_,hc⟩ := kernel_bound ha i hK
  refine ⟨C,?_⟩
  filter_upwards [hc] with n hn x hx
  exact ⟨fun z => kernel A (core ι n) i x (x-z),
    (continuous_kernel ha (smooth_core ι n) i x).comp (continuous_const.sub continuous_id),
    hn x hx,fun _ hz => kernel_outside _ _ _ _ hz,
    error_eq ha hf.locallyIntegrable (smooth_core ι n) (compact_core ι n) i x⟩

theorem exists_bump {K : Set (ι → ℝ)} (hk : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ K ⊆ closedBall 0 R := by
  obtain ⟨r,hr⟩ := hk.isBounded.subset_closedBall 0
  exact ⟨max 1 r,zero_lt_one.trans_le (le_max_left _ _),
    hr.trans (closedBall_subset_closedBall (le_max_right _ _))⟩

theorem Vanishes.test {e : ℕ → (ι → ℝ) → ℝ} (h : Vanishes e) (he : ∀ n, LocalSq (e n))
    (hp : Continuous p) (hk : HasCompactSupport p) :
    Tendsto (fun n => ∫ x, e n x * p x) atTop (𝓝 0) := by
  obtain ⟨R,hr,hr'⟩ := exists_bump hk.isCompact
  let b := bump ι R hr
  have hb : Continuous (fun x => b x ^ 2) := b.continuous.pow 2
  have hs : HasCompactSupport (fun x => b x ^ 2) :=
    b.hasCompactSupport.comp_left (g := fun t => t^2) (by simp)
  have hl := (h _ hb hs fun _ => sq_nonneg _).mul_const (∫ x, p x^2)
  rw [zero_mul] at hl
  have ht : Tendsto (fun n => (∫ x, e n x * p x)^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => sq_nonneg _) fun n => ?_
    have hm : MemLp (fun x => b x * e n x) 2 := by
      refine (memLp_two_iff_integrable_sq (f := fun x => b x * e n x)
        (b.continuous.measurable.mul (he n).measurable).aestronglyMeasurable).mpr ?_
      simp only [mul_pow]
      exact (he n).integrable_weight hb hs
    have he' (x) : b x * e n x * p x = e n x * p x := by
      by_cases hx : x ∈ tsupport p
      · rw [b.one_of_mem_closedBall (hr' hx), one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
    simpa only [he', mul_pow] using sq_integral_mul_le hm (hp.memLp_of_hasCompactSupport hk)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using ht.sqrt

theorem conv_test (hf : LocalSq f) (hp : Continuous p) (hk : HasCompactSupport p) :
    Tendsto (fun n => ∫ x, conv f (core ι n) x * p x) atTop (𝓝 (∫ x, f x * p x)) := by
  have ht := (vanishes_conv hf).test (fun n => (smooth_localSq hf n).sub hf) hp hk
  have hi (g : (ι → ℝ) → ℝ) (hg : LocalSq g) : Integrable (fun x => g x * p x) :=
    hg.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hp hk
  have he (n : ℕ) : ∫ x, (conv f (core ι n) x - f x) * p x =
      (∫ x, conv f (core ι n) x * p x) - ∫ x, f x * p x := by
    simp only [sub_mul, integral_sub (hi _ (smooth_localSq hf n)) (hi _ hf)]
  simp only [he] at ht
  simpa only [sub_add_cancel, zero_add] using ht.add_const (∫ x, f x * p x)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Elliptic
end
