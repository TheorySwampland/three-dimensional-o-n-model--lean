module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Spread
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! The Newton coefficient of a spin component is the lower limit of its
spectrum weighted by one minus the cosine on a coordinate axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {u : SpinSpace N}
  {F : Momentum → ℂ} {A : ℝ}

theorem momentumSq_vector (x y z : ℝ) : momentumSq ![x,y,z] = x ^ 2 + y ^ 2 + z ^ 2 := by
  simp [momentumSq,Fin.sum_univ_three]

theorem momentumSq_pos {k : Momentum} (h : k ≠ 0) : 0 < momentumSq k := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ i,by
    have hi' : k i ≠ 0 := hi
    positivity⟩

theorem pole_re (h : Tendsto (fun k => momentumSq k * F k) (𝓝[≠] 0) (𝓝 (A : ℂ))) :
    Tendsto (fun k => momentumSq k * (F k).re) (𝓝[≠] 0) (𝓝 A) := by
  have hr := (Complex.continuous_re.tendsto (A : ℂ)).comp h
  simpa only [Function.comp_def,Complex.re_ofReal_mul,Complex.ofReal_re] using hr

/-- Near the origin the spectrum is at most the Newton symbol with a larger coefficient. -/
theorem pole_upper (h : Tendsto (fun k => momentumSq k * F k) (𝓝[≠] 0) (𝓝 (A : ℂ)))
    {ε : ℝ} (hε : 0 < ε) : ∃ r : ℝ, 0 < r ∧ ∀ k : Momentum, k ≠ 0 → (∀ i, |k i| < r) →
      momentumSq k * (F k).re ≤ A + ε := by
  have he := (pole_re h).eventually_le_const (lt_add_of_pos_right A hε)
  rw [eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at he
  obtain ⟨r,hr,hb⟩ := he
  refine ⟨r,hr,fun k hk hi => hb ?_ hk⟩
  rw [dist_zero_right,pi_norm_lt_iff hr]
  exact hi

theorem tendsto_cosine : Tendsto (fun r : ℝ => 2 * (1 - Real.cos r) / r ^ 2) (𝓝[>] 0) (𝓝 1) := by
  have hc : Tendsto (fun r : ℝ => Real.sinc (r / 2) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun r : ℝ => Real.sinc (r / 2) ^ 2 :=
      (Real.continuous_sinc.comp (continuous_id.div_const 2)).pow 2
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : r ≠ 0 := ne_of_gt hr
  have h2 := Real.cos_two_mul (r / 2)
  rw [mul_div_cancel₀ r two_ne_zero] at h2
  have h3 := Real.sin_sq_add_cos_sq (r / 2)
  rw [Real.sinc_of_ne_zero (div_ne_zero hr0 two_ne_zero)]
  field_simp
  linarith

/-- The coefficient bounds the spectrum on a coordinate axis from below. -/
theorem pole_axis (hr : IsReflectionPositiveState ν.toMeasure)
    (hF : HasSymbol (spinKernel ν u u) 0 F)
    (h : Tendsto (fun k => momentumSq k * F k) (𝓝[≠] 0) (𝓝 (A : ℂ))) {s : ℝ} (hs : 0 < s)
    (hs1 : s < Real.pi) : A ≤ 2 * (1 - Real.cos s) * (F ![0,s,0]).re := by
  have hp : Tendsto (fun r : ℝ => (![0,r,0] : Momentum)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc := continuous_vector continuous_const continuous_id
        (continuous_const (y := (0:ℝ))) (f := fun _ => (0:ℝ))
      have h0 : (![0,id (0:ℝ),0] : Momentum) = 0 := by
        funext i
        fin_cases i <;> rfl
      have ht := hc.tendsto 0
      rw [h0] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ne_zero_of_coord 1 (ne_of_gt (show (0:ℝ) < r from hr))
  have hl := tendsto_cosine.mul ((pole_re h).comp hp)
  rw [one_mul] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsGT hs] with r ⟨hr0,hr1⟩
  have hm : ∀ {x : ℝ}, 0 < x → x < Real.pi → (![0,x,0] : Momentum) ∈ interior zone := fun h0 h1 =>
    mem_interior (by simp [Real.pi_pos]) (by rwa [abs_of_pos h0]) (by simp [Real.pi_pos])
  have hb := (spin_axis hr hF (i := 1) (j := 0) (l := 2) (by decide) (by decide) (by decide)
    (hm hr0 (hr1.trans hs1)) (ne_zero_of_coord 1 hr0.ne') (hm hs hs1) (ne_zero_of_coord 1 hs.ne')
    rfl rfl (show |r| ≤ |s| by rw [abs_of_pos hr0,abs_of_pos hs]; exact hr1.le)).2.2
  change (1 - Real.cos r) * _ ≤ (1 - Real.cos s) * _ at hb
  dsimp only [Function.comp_apply]
  rw [momentumSq_vector]
  have he : 2 * (1 - Real.cos r) / r ^ 2 * ((0 ^ 2 + r ^ 2 + 0 ^ 2) * (F ![0,r,0]).re) =
      2 * ((1 - Real.cos r) * (F ![0,r,0]).re) := by
    field_simp
    ring
  rw [he]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
