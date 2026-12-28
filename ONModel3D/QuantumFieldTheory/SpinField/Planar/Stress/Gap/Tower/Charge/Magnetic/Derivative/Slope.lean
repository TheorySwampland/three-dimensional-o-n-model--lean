module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Interval

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic.Mirror

open Filter
open scoped Topology ContDiff

/-! Differentiate a quadratic reflection estimate along a ray. Two
applications of the mean value theorem identify the limit of the
four-term reflection square, without choosing a Hilbert completion. -/

variable {k : ℝ × ℝ → ℝ} {t : ℝ}

def increment (k : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  (k (t,t) - k (t,0)) - (k (0,t) - k (0,0))

def mixed (k : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun p => fderiv ℝ k p (1,0)) z (0,1)

private theorem on_square (ht : 0 < t)
    (hk : ∀ u ∈ Set.Icc 0 t, ∀ v ∈ Set.Icc 0 t, ContDiffAt ℝ 2 k (u,v)) :
    ∃ u ∈ Set.Icc 0 t, ∃ v ∈ Set.Icc 0 t, increment k t / t^2 = mixed k (u,v) := by
  let d := fun z => fderiv ℝ k z (1,0)
  have h₁ (s : ℝ) (hs : s ∈ Set.Icc 0 t) (r : ℝ) (hr : r ∈ Set.Icc 0 t) :
      HasDerivAt (fun a => k (a,r)) (d (s,r)) s := by
    have he : HasDerivAt (fun a : ℝ => (a,r)) (1,0) s := by
      simpa using ((hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const r s)).hasDerivAt
    exact ((hk s hs r hr).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s he
  have h₂ (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      HasDerivAt (fun a => k (a,t) - k (a,0)) (d (s,t) - d (s,0)) s :=
    (h₁ s hs t (Set.right_mem_Icc.mpr ht.le)).sub
      (h₁ s hs 0 (Set.left_mem_Icc.mpr ht.le))
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope (fun a => k (a,t) - k (a,0))
    (fun s => d (s,t) - d (s,0)) ht
    (fun s hs => (h₂ s hs).continuousAt.continuousWithinAt)
    (fun s hs => h₂ s (Set.Ioo_subset_Icc_self hs))
  have hu' := Set.Ioo_subset_Icc_self hu
  have h₃ (r : ℝ) (hr : r ∈ Set.Icc 0 t) :
      HasDerivAt (fun b => d (u,b)) (mixed k (u,r)) r := by
    have he : HasDerivAt (fun b : ℝ => (u,b)) (0,1) r := by
      simpa using ((hasFDerivAt_const (𝕜 := ℝ) u r).prodMk (hasFDerivAt_id r)).hasDerivAt
    have hd : ContDiffAt ℝ 1 d (u,r) :=
      ((hk u hu' r hr).fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).clm_apply contDiffAt_const
    exact (hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r he
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope (fun b => d (u,b))
    (fun r => mixed k (u,r)) ht
    (fun r hr => (h₃ r hr).continuousAt.continuousWithinAt)
    (fun r hr => h₃ r (Set.Ioo_subset_Icc_self hr))
  refine ⟨u,hu',v,Set.Ioo_subset_Icc_self hv,?_⟩
  rw [hv',h,sub_zero,← div_mul_eq_div_div,sq,increment]

private theorem interval_near {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝 (0:ℝ), P s) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc 0 t, P s := by
  have ht : Tendsto (fun t : ℝ => Set.uIcc (0:ℝ) t) (𝓝[>] 0) (𝓝 0).smallSets :=
    tendsto_const_nhds.uIcc (tendsto_id.mono_left nhdsWithin_le_nhds)
  have he := ht.eventually (p := fun U => ∀ s ∈ U, P s)
    (eventually_smallSets.mpr ⟨_,h,fun _ hs _ h' => hs h'⟩)
  filter_upwards [he] with t hh
  exact fun _ h' => hh _ (Set.Icc_subset_uIcc h')

theorem increment_limit (h : ContDiffAt ℝ ∞ k (0,0)) :
    Tendsto (fun t : ℝ => increment k t / t^2) (𝓝[>] 0) (𝓝 (mixed k (0,0))) := by
  have hm : ContDiffAt ℝ ∞ (mixed k) (0,0) :=
    (((h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiffAt_const
  refine tendsto_def.mpr fun S hS => ?_
  have he : ∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), ContDiffAt ℝ 2 k z ∧ mixed k z ∈ S :=
    ((h.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).eventually (by simp)).and
      (hm.continuousAt hS)
  rw [nhds_prod_eq] at he
  obtain ⟨_,ha,_,hb,hh⟩ := eventually_prod_iff.mp he
  filter_upwards [self_mem_nhdsWithin,interval_near ha,interval_near hb] with t ht hu hv
  obtain ⟨a,ha',b,hb',h'⟩ := on_square (k := k) ht
    (fun x hx y hy => (hh (hu x hx) (hv y hy)).1)
  change increment k t / t^2 ∈ S
  rw [h']
  exact (hh (hu _ ha') (hv _ hb')).2

theorem slope_bound {f : ℝ → ℝ} {d ε : ℝ} (hk : ContDiffAt ℝ ∞ k (0,0))
    (hf : HasDerivAt f d 0) (hε : 0 ≤ ε)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), (f t - f 0)^2 ≤ ε^2 * increment k t) :
    |d| ≤ ε * Real.sqrt |mixed k (0,0)| := by
  have h₁ := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2.pow 2
  have h₂ := (increment_limit hk).const_mul (ε^2)
  have hd : d^2 ≤ ε^2 * mixed k (0,0) := by
    refine le_of_tendsto_of_tendsto h₁ h₂ ?_
    filter_upwards [h] with t ht
    rw [slope_def_field,sub_zero,div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right ht (sq_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg d) (mul_nonneg hε (Real.sqrt_nonneg _))).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (abs_nonneg _)]
  exact hd.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Magnetic.Mirror
end
