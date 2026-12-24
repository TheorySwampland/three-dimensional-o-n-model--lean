module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Magnet
public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Family
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Balance
import Mathlib.Tactic.Linarith

/-! The moments of a rough prediction and of its mean given the environment, and its
small pairing with the magnetic source, continuity/stiffness.md, (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open CenterPlane (observed observed_le)
open Color (shade cover quench Disintegrates)
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact (integral_mul_le Within)
open Cut (SignDecay extent inset predict rough live sum_live sum_live_one ne_zero_of_live IsMixture lift)
open Mark (Axes)
open Markov (given level)
open Orbit (cond cond_given)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {X Y : Spin N} {S : Finset Site} {G : SpinConfiguration N → ℝ} {F : ℕ → SpinConfiguration N → ℝ}
  {w : ℝ → ℕ → Finset Site → ℝ} {ℓ : RealTest → ℝ} {K : Site → SpinConfiguration N → ℝ} {C : ℝ}
  {D V : ℝ → ℕ → Site → SpinConfiguration N → ℝ} {L : ℕ} {g : RealTest}

/-- A prediction does not increase even moments. -/
theorem integral_predict_pow (hg : IsGibbsState β ν) (hG : Continuous G)
    (hd : DependsOn G ((S : Set Site)ᶜ)) {p : ℕ} (hp : Even p) :
    ∫ σ, predict β ν S G σ ^ p ∂ν.toMeasure ≤ ∫ σ, G σ ^ p ∂ν.toMeasure := by
  have hi {f : SpinConfiguration N → ℝ} (hf : Continuous f) {μ : Measure (SpinConfiguration N)}
      [IsFiniteMeasure μ] : Integrable f μ := Orbit.Turn.integrable_continuous hf
  have he : predict β ν S G =ᵐ[ν.toMeasure] cond (observed N S) ν.toMeasure G :=
    (Cut.predict_ae hg hG hd).trans (cond_given _ hG).symm
  have hGp : Continuous fun σ => G σ ^ p := hG.pow p
  rw [← Orbit.integral_cond (m := observed N S) (observed_le N _) hGp]
  refine integral_mono_ae (hi ((Cut.continuous_predict hG hd).pow p))
    (Orbit.integrable_cond (observed_le N _) hGp) ?_
  filter_upwards [he] with σ hσ
  rw [hσ]
  exact Orbit.IsRegular.integral_pow_le hp (hi hG) (hi (hG.pow p))

/-- The averaged prediction is continuous and does not increase even moments. -/
theorem rough_pow (hg : IsGibbsState β ν) (hG : Continuous G) (hl : DependsOn G {x | x 0 < 0}) {M n : ℕ}
    {u : Finset Site → ℝ} (hu : IsMixture M n u) {p : ℕ} (hp : Even p) :
    Continuous (rough β ν M u G) ∧
      ∫ σ, rough β ν M u G σ ^ p ∂ν.toMeasure ≤ ∫ σ, G σ ^ p ∂ν.toMeasure := by
  have hd (S : Finset Site) (hS : S ∈ live M u) : DependsOn G ((S : Set Site)ᶜ) := hl.mono (by
    intro x hx hxS
    exact absurd (Cut.rim_le_iff.mp (Cut.mem_outer.mp (hu.subset_outer (ne_zero_of_live hS) hxS))).1
      (not_le.mpr hx))
  have hc (S : Finset Site) (hS : S ∈ live M u) := Cut.continuous_predict (β := β) (ν := ν) hG (hd S hS)
  have e : rough β ν M u G = fun σ => ∑ S ∈ live M u, u S * predict β ν S G σ :=
    funext fun σ => sum_live M u fun S => predict β ν S G σ
  have hcr : Continuous (rough β ν M u G) := by
    rw [e]
    exact continuous_finsetSum _ fun S hS => continuous_const.mul (hc S hS)
  have hi (S : Finset Site) (hS : S ∈ live M u) :
      Integrable (fun σ => u S * predict β ν S G σ ^ p) ν.toMeasure :=
    Orbit.Turn.integrable_continuous (continuous_const.mul ((hc S hS).pow p))
  refine ⟨hcr, (integral_mono (Orbit.Turn.integrable_continuous (hcr.pow p))
    (integrable_finsetSum _ hi) fun σ => ?_).trans ?_⟩
  · have h1 := (hp.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := live M u) (w := u)
      (p := fun S => predict β ν S G σ) (fun S _ => hu.nonneg S) (sum_live_one hu)
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h1
    rw [e]
    exact h1
  · rw [integral_finsetSum _ hi]
    simp only [integral_const_mul]
    refine (Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
      (integral_predict_pow hg hG (hd S hS) hp) (hu.nonneg S)).trans_eq ?_
    rw [← Finset.sum_mul, sum_live_one hu, one_mul]

/-- The mean given the environment does not increase even moments. -/
theorem integral_quench_pow (hβ : 0 ≤ β) (hd : Disintegrates β 0 E ν) (hG : Continuous G) {p : ℕ}
    (hp : Even p) : ∫ σ, quench β 0 E G σ ^ p ∂ν.toMeasure ≤ ∫ σ, G σ ^ p ∂ν.toMeasure := by
  have hGp : Continuous fun σ => G σ ^ p := hG.pow p
  rw [hd _ hGp]
  refine integral_mono_of_nonneg (ae_of_all _ fun σ => hp.pow_nonneg _)
    (Color.integrable_quench hβ 0 E hGp) (ae_of_all _ fun σ => ?_)
  simp only
  rw [Cut.quench_eq hG, Cut.quench_eq hGp]
  exact Orbit.IsRegular.integral_pow_le hp (Cut.integrable_signs (Cut.continuous_lift_right hG σ) σ)
    (Cut.integrable_signs ((Cut.continuous_lift_right hG σ).pow p) σ)

/-- The pairing of the mean of the rough prediction with the magnetic source. -/
theorem Cuts.source_le (hc : Cuts β E ν F ℓ K w C D V) (hβ : 0 < β) (hν : IsPhase β ν)
    (hE : IsFrame E X Y) (hY : ⟪Y.val, magnetization ν⟫_ℝ = 0) (hd : Disintegrates β 0 E ν)
    (hs : SignDecay β E ν) (hw : ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop,
      IsMixture (extent R) (inset ε R) (w ε R)) (hFc : ∀ᶠ R in atTop, Continuous (F R))
    (hl : ∀ᶠ R in atTop, DependsOn (F R) {x | x 0 < 0})
    (hF : ∃ k, ∀ᶠ R in atTop, ∫ σ, F R σ ^ 2 ∂ν.toMeasure ≤ k) (ho : Orthogonal ν Y F)
    (hg : ∀ x, |g x| ≤ 1) (hgL : Within L g) (hgc : HasCompactSupport (⇑g))
    (hW : ∃ k, ∀ᶠ R : ℕ in atTop, ∫ σ, window ν Y g R σ ^ 2 ∂ν.toMeasure ≤ k) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ θ : ℝ, 0 < θ → ∀ᶠ R : ℕ in atTop,
      |∫ σ, quench β 0 E (rough β ν (extent R) (w ε R) (F R)) σ * tally E L R g σ ∂ν.toMeasure| ≤
        C₃ * √ε + θ := by
  obtain ⟨k₁, hk₁⟩ := hF
  obtain ⟨k₂, hk₂⟩ := hW
  obtain ⟨c, hc0, hvar⟩ := exists_tally_variance (g := g) hβ.le hν.stationary hd hs L hg
  refine ⟨√C * √(2 * k₂), by positivity, fun ε hε θ hθ => ?_⟩
  have h1 : Tendsto (fun R : ℕ => √k₁ * √(c / (R:ℝ) ^ 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun R : ℕ => c / (R:ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    have h3 := ((Real.continuous_sqrt.tendsto 0).comp h2).const_mul √k₁
    simpa using h3
  have h2 := ((ho g hgc).const_mul √2).eventually (Metric.ball_mem_nhds _ (half_pos hθ))
  filter_upwards [hw ε hε, hFc, hl, hk₁, hk₂, (hc.budget ε hε).close, eventually_ge_atTop 1,
    h1.eventually (ge_mem_nhds (half_pos hθ)), h2] with R e1 e2 e3 e4 e5 e6 hR e7 e8
  let H := rough β ν (extent R) (w ε R) (F R)
  let W := tally E L R g
  let P := plane ν (F R)
  obtain ⟨hHc, hH2⟩ := rough_pow hν.gibbs e2 e3 e1 even_two
  have hWc : Continuous W := continuous_tally E L R g
  obtain ⟨b₁, hb₁⟩ := Color.exists_bound hHc
  obtain ⟨b₂, hb₂⟩ := Color.exists_bound hWc
  have hc2 {f : SpinConfiguration N → ℝ} (hf : Continuous f) : MemLp f 2 ν.toMeasure :=
    hf.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hQm : Measurable (quench β 0 E W) := Color.measurable_quench hβ.le 0 E hWc
  have hQb := Color.abs_quench_le β 0 E hb₂
  have hQH : Measurable (quench β 0 E H) := Color.measurable_quench hβ.le 0 E hHc
  have hQ2 : MemLp (quench β 0 E W) 2 ν.toMeasure :=
    MemLp.of_bound hQm.aestronglyMeasurable b₂ (ae_of_all _ hQb)
  have hP2 : MemLp P 2 ν.toMeasure := Markov.memLp_given ν (level 0 0) ⟨F R, e2⟩
  have t1 := Decouple.integral_mul_env hβ.le hd hWc.measurable hb₂ hQH (Color.abs_quench_le β 0 E hb₁)
    (Color.quench_cover β 0 E H)
  have t2 := Decouple.integral_mul_env hβ.le hd hHc.measurable hb₁ hQm hQb (Color.quench_cover β 0 E W)
  have i1 : Integrable (fun σ => (H σ - P σ) * W σ) ν.toMeasure :=
    ((hc2 hHc).sub hP2).integrable_mul (hc2 hWc)
  have i2 : Integrable (fun σ => P σ * W σ) ν.toMeasure := hP2.integrable_mul (hc2 hWc)
  have i3 : Integrable (fun σ => H σ * (W σ - quench β 0 E W σ)) ν.toMeasure :=
    (hc2 hHc).integrable_mul ((hc2 hWc).sub hQ2)
  have hsplit : ∫ σ, quench β 0 E H σ * W σ ∂ν.toMeasure = ∫ σ, (H σ - P σ) * W σ ∂ν.toMeasure +
      ∫ σ, P σ * W σ ∂ν.toMeasure - ∫ σ, H σ * (W σ - quench β 0 E W σ) ∂ν.toMeasure := by
    have t3 : ∫ σ, quench β 0 E H σ * W σ ∂ν.toMeasure = ∫ σ, H σ * quench β 0 E W σ ∂ν.toMeasure := by
      rw [t2]
      refine Eq.trans ?_ (t1.trans ?_)
      · exact integral_congr_ae (ae_of_all _ fun σ => mul_comm _ _)
      · exact integral_congr_ae (ae_of_all _ fun σ => mul_comm _ _)
    have i12 : Integrable (fun σ => (H σ - P σ) * W σ + P σ * W σ) ν.toMeasure := i1.add i2
    rw [t3, ← integral_add i1 i2, ← integral_sub i12 i3]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only
    ring
  have hWw : ∫ σ, W σ ^ 2 ∂ν.toMeasure ≤ 2 * k₂ := by
    have h3 (σ : SpinConfiguration N) : W σ ^ 2 = 2 * window ν Y g R σ ^ 2 := by
      simp only [W]
      rw [tally_eq hE hY hgL hR, mul_pow, Real.sq_sqrt (by norm_num)]
    simp only [h3, integral_const_mul]
    exact mul_le_mul_of_nonneg_left e5 (by norm_num)
  have b1 : |∫ σ, (H σ - P σ) * W σ ∂ν.toMeasure| ≤ √C * √(2 * k₂) * √ε := by
    refine (abs_integral_le_integral_abs.trans (integral_mul_le ((hc2 hHc).sub hP2) (hc2 hWc))).trans ?_
    refine (mul_le_mul (Real.sqrt_le_sqrt e6) (Real.sqrt_le_sqrt hWw) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq ?_
    rw [Real.sqrt_mul hc.nonneg]
    ring
  have b2 : |∫ σ, P σ * W σ ∂ν.toMeasure| ≤ θ / 2 := by
    have h3 : ∫ σ, P σ * W σ ∂ν.toMeasure = √2 * ∫ σ, plane ν (F R) σ * window ν Y g R σ ∂ν.toMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [W, P]
      rw [tally_eq hE hY hgL hR]
      ring
    rw [mul_zero, Real.dist_eq, sub_zero] at e8
    rw [h3]
    exact e8.le
  have b3 : |∫ σ, H σ * (W σ - quench β 0 E W σ) ∂ν.toMeasure| ≤ θ / 2 := by
    refine (abs_integral_le_integral_abs.trans (integral_mul_le (hc2 hHc) ((hc2 hWc).sub hQ2))).trans ?_
    exact (mul_le_mul (Real.sqrt_le_sqrt (hH2.trans e4)) (Real.sqrt_le_sqrt (hvar R hR))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans e7
  change |∫ σ, quench β 0 E H σ * W σ ∂ν.toMeasure| ≤ _
  rw [hsplit]
  have a1 := abs_le.mp b1
  have a2 := abs_le.mp b2
  have a3 := abs_le.mp b3
  exact abs_le.mpr ⟨by linarith [a1.1, a2.1, a3.2], by linarith [a1.2, a2.2, a3.1]⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
