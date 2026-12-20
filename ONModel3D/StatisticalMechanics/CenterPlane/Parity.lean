module

public import ONModel3D.StatisticalMechanics.CenterPlane.Probe

/-! Parity and full support of the sphere law in center-plane/short.md, line 42.
Use a signed linear weight for odd powers. The final continuity argument
also covers directions tangent to the sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {x : Spin N} {L : C(Spin N,ℝ) →L[ℝ] ℝ}
variable {k : ℕ}

theorem on_closed_half {u : SpinSpace N} {f : SpinSpace N → ℝ}
    (hf : Continuous f) (h : ∀ v, ⟪x.val,v⟫_ℝ < 0 → 0 ≤ f v)
    (hu : ⟪x.val,u⟫_ℝ ≤ 0) : 0 ≤ f u := by
  have hc : Continuous (fun t : ℝ => f (u - t • x.val)) :=
    hf.comp (continuous_const.sub (continuous_id.smul continuous_const))
  have ht : Tendsto (fun t : ℝ => f (u - t • x.val)) (𝓝[>] 0) (𝓝 (f u)) := by
    simpa only [zero_smul, sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply h
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere x,one_pow,mul_one]
  exact sub_neg.mpr (hu.trans_lt ht)

private theorem odd_vanish {f : SpinSpace N → ℝ} (hf : Continuous f)
    (ho : ∀ u, f (-u) = -f u)
    (hp : ∀ u, ⟪x.val,u⟫_ℝ < 0 → 0 ≤ f u)
    (hz : ∀ u : Spin N, ⟪x.val,u.val⟫_ℝ * f u.val = 0)
    (hs : ∀ u : SpinSpace N, u ≠ 0 →
      f (‖u‖⁻¹ • u) = 0 → f u = 0) (u : SpinSpace N) : f u = 0 := by
  have hn (v : SpinSpace N) (hv : ⟪x.val,v⟫_ℝ < 0) : f v = 0 := by
    have hv' : v ≠ 0 := by rintro rfl; simp at hv
    have hw : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv')]
    apply hs v hv'
    have he := hz ⟨_,mem_sphere_zero_iff_norm.mpr hw⟩
    have hne : ⟪x.val,‖v‖⁻¹ • v⟫_ℝ ≠ 0 := by
      rw [real_inner_smul_right]
      exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv')) hv.ne
    exact (mul_eq_zero.mp he).resolve_left hne
  have hneg (v : SpinSpace N) (hv : ⟪x.val,v⟫_ℝ < 0) : 0 ≤ -f v := by rw [hn v hv, neg_zero]
  have he (v : SpinSpace N) (hv : ⟪x.val,v⟫_ℝ ≤ 0) : f v = 0 :=
    le_antisymm (neg_nonneg.mp (on_closed_half hf.neg hneg hv)) (on_closed_half hf hp hv)
  rcases le_total ⟪x.val,u⟫_ℝ 0 with hu | hu
  · exact he u hu
  · simpa only [ho, neg_eq_zero] using he (-u) (by rwa [inner_neg_right, neg_nonpos])

private theorem sphere_zero {F : Spin N → ℝ} (hc : Continuous F)
    (hn : ∀ x, 0 ≤ F x) (hi : (∫ u, F u ∂sphereLaw N) = 0) (x : Spin N) : F x = 0 := by
  by_contra hx
  exact (hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := sphereLaw N)
    (.of_compactSpace _) hn hx).ne' hi

theorem moment_zero_of_sign (hp : ∀ u : SpinSpace N, ⟪x.val,u⟫_ℝ < 0 → 0 ≤ moment L k u)
    (hi : (∫ u : Spin N, moment L k u.val ∂sphereLaw N) = 0)
    (hj : (∫ u : Spin N, ⟪x.val,u.val⟫_ℝ * moment L k u.val ∂sphereLaw N) = 0)
    (u : SpinSpace N) (hu : u ≠ 0) : moment L k u = 0 := by
  have hc : Continuous (fun v : Spin N => moment L k v.val) :=
    (continuous_moment L k).comp continuous_subtypeVal
  have hs (v : SpinSpace N) (hv : v ≠ 0) (he : moment L k (‖v‖⁻¹ • v) = 0) :
      moment L k v = 0 := by
    rw [moment_smul] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr hv)))
  rcases Nat.even_or_odd k with hk | hk
  · have h (v : SpinSpace N) : 0 ≤ moment L k v := by
      rcases le_total ⟪x.val,v⟫_ℝ 0 with hv | hv
      · exact on_closed_half (continuous_moment L k) hp hv
      · have h := on_closed_half (continuous_moment L k) hp
          (u := (-1:ℝ) • v) (by rw [real_inner_smul_right,neg_one_mul,neg_nonpos]; exact hv)
        rwa [moment_smul,hk.neg_pow,one_pow,one_mul] at h
    apply hs u hu
    have hw : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    exact sphere_zero hc (fun v => h v.val) hi ⟨_,mem_sphere_zero_iff_norm.mpr hw⟩
  · have ho (v : SpinSpace N) : moment L k (-v) = -moment L k v := by
      rw [← neg_one_smul ℝ v, moment_smul,hk.neg_pow,one_pow,neg_one_mul]
    refine odd_vanish (continuous_moment L k) ho hp ?_ hs u
    have hh : Continuous fun v : Spin N => -(⟪x.val,v.val⟫_ℝ * moment L k v.val) :=
      ((continuous_const.inner continuous_subtypeVal).mul hc).neg
    have hi' := congrArg Neg.neg hj
    rw [← integral_neg, neg_zero] at hi'
    have hn (v : Spin N) : 0 ≤ -(⟪x.val,v.val⟫_ℝ * moment L k v.val) := by
      apply neg_nonneg.mpr
      rcases le_total ⟪x.val,v.val⟫_ℝ 0 with hv | hv
      · exact mul_nonpos_of_nonpos_of_nonneg hv (on_closed_half (continuous_moment L k) hp hv)
      · have h := on_closed_half (continuous_moment L k) hp
          (u := -v.val) (by rwa [inner_neg_right, neg_nonpos])
        rw [ho] at h
        exact mul_nonpos_of_nonneg_of_nonpos hv (neg_nonneg.mp h)
    exact fun v => neg_eq_zero.mp (sphere_zero hh hn hi' v)

theorem eq_zero_of_moments (h : ∀ n : ℕ, ∀ u : Spin N, moment L n u.val = 0) : L = 0 := by
  refine DotKernel.AnnihilatesPowers.eq_zero (a := spinCoordinate N) ?_ (spinCoordinate_separates N)
  intro n
  rw [DotKernel.both_apply]
  refine Eq.trans (congrArg L ?_) (map_zero L)
  ext x
  change L ((DotKernel.gram (spinCoordinate N) ^ n) x) = 0
  have he : DotKernel.gram (spinCoordinate N) x = probe x.val := by
    ext y
    rw [DotKernel.gram_apply, probe_apply, PiLp.inner_apply]
    simp only [Real.inner_apply]
    rfl
  rw [ContinuousMap.pow_apply, he]
  exact h n x

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
