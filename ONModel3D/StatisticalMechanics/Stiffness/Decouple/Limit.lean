module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Site
public import ONModel3D.StatisticalMechanics.Stiffness.Window.Pure
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The prediction of a local function from one spin and all spins outside a large
box. In a pure state the far spins do not contribute in the limit, and the mean
square is at most a constant times the mean square of the prediction from the
single spin, read as an unnormalized density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter MeasureTheory Function
open ExternalField (resample_mul_exterior)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {x : Site} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {X : C(SpinConfiguration N, ℝ)} {S B : Finset Site}

/-- The function X with the spin s at x, times the density of s. -/
def probe (β : ℝ) (x : Site) (X : C(SpinConfiguration N, ℝ)) (s : Spin N) :
    C(SpinConfiguration N, ℝ) :=
  ⟨fun σ => odds β x s σ * X (update σ x s),
    ((continuous_odds β x).comp (Continuous.prodMk_right s)).mul
      (X.continuous.comp ((continuous_replace x).comp (Continuous.prodMk_right s)))⟩

theorem continuous_probe (β : ℝ) (x : Site) (X : C(SpinConfiguration N, ℝ)) :
    Continuous fun p : Spin N × SpinConfiguration N => probe β x X p.1 p.2 :=
  (continuous_odds β x).mul (X.continuous.comp (continuous_replace x))

/-- The unnormalized prediction of X from the spin s at x. -/
def shadow (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (x : Site)
    (X : C(SpinConfiguration N, ℝ)) (s : Spin N) : ℝ := ∫ σ, probe β x X s σ ∂ν.toMeasure

theorem continuous_shadow (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (x : Site)
    (X : C(SpinConfiguration N, ℝ)) : Continuous (shadow β ν x X) := by
  have h := continuous_parametric_integral_of_continuous (μ := ν.toMeasure)
    (f := fun s σ => probe β x X s σ) (continuous_probe β x X) isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

/-- The pairing with a function of the spin at x. -/
theorem integral_mul_site (hg : IsGibbsState β ν) (x : Site) (X : C(SpinConfiguration N, ℝ))
    {A : Spin N → ℝ} (hA : Continuous A) :
    ∫ σ, X σ * A (σ x) ∂ν.toMeasure = ∫ s, shadow β ν x X s * A s ∂sphereLaw N := by
  have hc : Continuous fun σ : SpinConfiguration N => X σ * A (σ x) :=
    X.continuous.mul (hA.comp (continuous_apply x))
  rw [← integral_renew hg x hc.aestronglyMeasurable, integral_renewal]
  refine (integral_prod (fun p : Spin N × SpinConfiguration N => odds β x p.1 p.2 *
    (X (update p.2 x p.1) * A (update p.2 x p.1 x))) (integrable_prod
      ((continuous_odds β x).mul (hc.comp (continuous_replace x))))).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [update_self, shadow, ← mul_assoc]
  rw [integral_mul_const]
  rfl

/-- A continuous function of finitely many spins is a cylinder function. -/
theorem exists_observe {G : C(SpinConfiguration N, ℝ)} (h : DependsOn G (S : Set Site)) :
    ∃ F : C(Pattern N S, ℝ), observe F = G := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  refine ⟨⟨fun η => G (fillRegion S (fun _ => s) η),
    G.continuous.comp (continuous_fill S _)⟩, ?_⟩
  ext σ
  refine h fun z hz => ?_
  exact dite_eq_left hz

theorem dependsOn_probe (hX : DependsOn X (S : Set Site)) (β : ℝ) (x : Site) (s : Spin N) :
    DependsOn (probe β x X s) (↑(S ∪ ((incidentBonds {x}).image Prod.fst ∪
      (incidentBonds {x}).image target)) : Set Site) := by
  intro σ τ h
  have hs {z : Site} (hz : z ∈ S ∪ ((incidentBonds {x}).image Prod.fst ∪
      (incidentBonds {x}).image target)) (u : Spin N) : update σ x u z = update τ x u z := by
    by_cases he : z = x
    · subst he
      simp
    · rw [update_of_ne he, update_of_ne he]
      exact h z hz
  have ht (u : Spin N) : tie x u σ = tie x u τ := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hs (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he))),
      hs (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)))]
  have hX' : X (update σ x s) = X (update τ x s) :=
    hX fun z hz => hs (Finset.mem_union_left _ hz) s
  change odds β x s σ * X (update σ x s) = odds β x s τ * X (update τ x s)
  simp only [odds, ht, hX']

theorem update_fill (hx : x ∈ B) (σ : SpinConfiguration N) (η : Pattern N B) (s : Spin N) :
    update (fillRegion B σ η) x s = fillRegion (B.erase x) (update σ x s)
      fun i => η ⟨i.val, Finset.mem_of_mem_erase i.property⟩ := by
  funext z
  by_cases hz : z = x
  · subst hz
    simp [fillRegion]
  · by_cases hB : z ∈ B <;> simp [fillRegion, hz, hB]

theorem continuous_resample_probe (β : ℝ) (B : Finset Site) (x : Site)
    (X : C(SpinConfiguration N, ℝ)) : Continuous
      fun p : Spin N × SpinConfiguration N => resample β B (probe β x X p.1) p.2 := by
  refine continuous_finiteExpectation (X := Spin N × SpinConfiguration N) continuous_const
    (b := fun p x => (p.2 x).val)
    (f := fun p η => probe β x X p.1 (fillRegion B p.2 η)) ?_ ?_
  · exact continuous_pi fun z =>
      continuous_subtypeVal.comp ((continuous_apply z).comp continuous_snd)
  · have h1 : Continuous fun q : (Spin N × SpinConfiguration N) × Pattern N B =>
        fillRegion B q.1.2 q.2 := (continuous_fillRegion B).comp
      (f := fun q : (Spin N × SpinConfiguration N) × Pattern N B => (q.1.2, q.2))
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact Continuous.comp (g := fun p : Spin N × SpinConfiguration N => probe β x X p.1 p.2)
      (f := fun q : (Spin N × SpinConfiguration N) × Pattern N B =>
        (q.1.1, fillRegion B q.1.2 q.2)) (continuous_probe β x X)
          ((continuous_fst.comp continuous_fst).prodMk h1)

/-- The prediction from x and the exterior of B in terms of the exterior alone. -/
theorem integral_resample_sq_le (hg : IsGibbsState β ν) (hx : x ∈ B)
    (X : C(SpinConfiguration N, ℝ)) :
    ∫ σ, resample β (B.erase x) X σ ^ 2 ∂ν.toMeasure ≤ Real.exp (12 * |β|) *
      ∫ p, resample β B (probe β x X p.1) p.2 ^ 2 ∂(sphereLaw N).prod ν.toMeasure := by
  let h : C(SpinConfiguration N, ℝ) := ⟨_, continuous_resample β (B.erase x) X⟩
  let P := (sphereLaw N).prod ν.toMeasure
  let U (p : Spin N × SpinConfiguration N) := resample β B (probe β x X p.1) p.2
  let V (p : Spin N × SpinConfiguration N) := h (update p.2 x p.1)
  let A := ∫ σ, h σ ^ 2 ∂ν.toMeasure
  let c := Real.exp (12 * |β|)
  have hc : 0 < c := Real.exp_pos _
  have cU : Continuous U := continuous_resample_probe β B x X
  have cV : Continuous V := h.continuous.comp (continuous_replace x)
  have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hV : ∫ p, V p ^ 2 ∂P ≤ c * A := by
    have h1 := integral_renew hg x (F := fun σ => h σ ^ 2) (h.continuous.pow 2).aestronglyMeasurable
    rw [integral_renewal] at h1
    change _ ≤ c * ∫ σ, h σ ^ 2 ∂ν.toMeasure
    rw [← h1, ← integral_const_mul]
    refine integral_mono (integrable_prod (cV.pow 2)) (integrable_prod (continuous_const.mul
      ((continuous_odds β x).mul (cV.pow 2)))) fun p => ?_
    have := mul_le_mul_of_nonneg_right (one_le_odds β x p.1 p.2) (sq_nonneg (V p))
    calc V p ^ 2 = 1 * V p ^ 2 := (one_mul _).symm
      _ ≤ _ := this
      _ = _ := by ring
  have hUV : A = ∫ p, U p * V p ∂P := by
    have h1 : A = ∫ σ, X σ * h σ ∂ν.toMeasure := (Window.integral_mul_resample hg (B.erase x) X).symm
    rw [h1, ← integral_renew hg x (F := fun σ => X σ * h σ)
      (X.continuous.mul h.continuous).aestronglyMeasurable, integral_renewal]
    have e1 := integral_prod (μ := sphereLaw N) (ν := ν.toMeasure)
      (fun p => odds β x p.1 p.2 * (X (update p.2 x p.1) * h (update p.2 x p.1)))
      (integrable_prod ((continuous_odds β x).mul ((X.continuous.mul h.continuous).comp
        (continuous_replace x))))
    have e2 := integral_prod (μ := sphereLaw N) (ν := ν.toMeasure) (fun p => U p * V p)
      (integrable_prod (cU.mul cV))
    refine e1.trans (Eq.trans ?_ e2.symm)
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    let W : C(SpinConfiguration N, ℝ) := ⟨fun σ => V (s, σ), cV.comp (Continuous.prodMk_right s)⟩
    have hW (σ : SpinConfiguration N) (η : Pattern N B) : W (fillRegion B σ η) = W σ := by
      change h (update (fillRegion B σ η) x s) = h (update σ x s)
      rw [update_fill hx]
      exact resample_fill β (B.erase x) X _ _
    have h2 := Window.integral_resample hg B (probe β x X s * W)
    simp only [resample_mul_exterior β B (probe β x X s) W hW] at h2
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun σ => ?_)) h2
    change odds β x s σ * (X (update σ x s) * h (update σ x s)) =
      odds β x s σ * X (update σ x s) * h (update σ x s)
    ring
  have hU0 : 0 ≤ ∫ p, U p ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hm {F : Spin N × SpinConfiguration N → ℝ} (hF : Continuous F) : MemLp F 2 P :=
    hF.memLp_of_hasCompactSupport (.of_compactSpace _)
  have h3 : A ≤ √(∫ p, U p ^ 2 ∂P) * √(c * A) := by
    refine (hUV.trans_le ((le_abs_self _).trans (abs_integral_le_integral_abs.trans
      (Compact.integral_mul_le (hm cU) (hm cV))))).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV) (Real.sqrt_nonneg _)
  change A ≤ c * ∫ p, U p ^ 2 ∂P
  rcases hA0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have h4 := pow_le_pow_left₀ hA0 h3 2
    rw [mul_pow, Real.sq_sqrt hU0, Real.sq_sqrt (by positivity)] at h4
    refine le_of_mul_le_mul_right ?_ h0
    calc A * A = A ^ 2 := (sq A).symm
      _ ≤ _ := h4
      _ = _ := by ring

/-- The far spins do not contribute in the limit of a large box. -/
theorem eventually_resample_sq_le (hp : IsPureGibbsState β ν) (hg : IsGibbsState β ν)
    (hX : DependsOn X (S : Set Site)) (x : Site) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℕ in atTop,
      ∫ σ, resample β ((box r).erase x) X σ ^ 2 ∂ν.toMeasure ≤
        Real.exp (12 * |β|) * ∫ s, shadow β ν x X s ^ 2 ∂sphereLaw N + ε := by
  let S' := S ∪ ((incidentBonds {x}).image Prod.fst ∪ (incidentBonds {x}).image target)
  let c := Real.exp (12 * |β|)
  have hc : 0 < c := Real.exp_pos _
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.mp (eventually_subset_box S')
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_probe β x X).continuousOn
  have hM' (s : Spin N) : ‖probe β x X s‖ ≤ |M| :=
    (ContinuousMap.norm_le _ (abs_nonneg M)).mpr fun σ =>
      (hM (s, σ) (Set.mem_univ _)).trans (le_abs_self M)
  let q (r : ℕ) (s : Spin N) := ∫ σ, resample β (box (r + r₀)) (probe β x X s) σ ^ 2 ∂ν.toMeasure
  have h1 (s : Spin N) : Tendsto (fun r => q r s) atTop (𝓝 (shadow β ν x X s ^ 2)) := by
    obtain ⟨F, hF⟩ := exists_observe (dependsOn_probe hX β x s)
    have h2 := Window.tendsto_sq_resample_sub hp hg (r₀ := r₀)
      (fun r => hr₀ (r + r₀) (Nat.le_add_left _ _)) F
    rw [hF] at h2
    have h3 := h2.add_const (shadow β ν x X s ^ 2)
    rw [zero_add] at h3
    refine h3.congr fun r => ?_
    let R : C(SpinConfiguration N, ℝ) := ⟨_, continuous_resample β (box (r + r₀)) (probe β x X s)⟩
    let g := shadow β ν x X s
    have hi (G : C(SpinConfiguration N, ℝ)) : Integrable G ν.toMeasure :=
      G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have h4 : ∫ σ, R σ ∂ν.toMeasure = g := (Window.integral_resample hg _ _).symm
    have h5 : (fun σ => (R σ - g) ^ 2) = fun σ => R σ ^ 2 - (2 * g * R σ - g ^ 2) :=
      funext fun σ => by ring
    change ∫ σ, (R σ - g) ^ 2 ∂ν.toMeasure + g ^ 2 = ∫ σ, R σ ^ 2 ∂ν.toMeasure
    have h6 : ∫ σ, (R σ ^ 2 - (2 * g * R σ - g ^ 2)) ∂ν.toMeasure =
        ∫ σ, R σ ^ 2 ∂ν.toMeasure - ∫ σ, (2 * g * R σ - g ^ 2) ∂ν.toMeasure :=
      integral_sub (hi (R ^ 2)) (((hi R).const_mul _).sub (integrable_const _))
    have h7 : ∫ σ, (2 * g * R σ - g ^ 2) ∂ν.toMeasure =
        ∫ σ, 2 * g * R σ ∂ν.toMeasure - ∫ _, g ^ 2 ∂ν.toMeasure :=
      integral_sub ((hi R).const_mul _) (integrable_const _)
    rw [h5, h6, h7, integral_const_mul, h4]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have h2 : Tendsto (fun r => ∫ s, q r s ∂sphereLaw N) atTop
      (𝓝 (∫ s, shadow β ν x X s ^ 2 ∂sphereLaw N)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => |M| ^ 2) (fun r => ?_)
      (integrable_const _) (fun r => Eventually.of_forall fun s => ?_) (Eventually.of_forall h1)
    · exact (((continuous_resample_probe β (box (r + r₀)) x X).pow 2).stronglyMeasurable
        |>.integral_prod_right').aestronglyMeasurable
    · refine (norm_integral_le_of_norm_le_const (C := |M| ^ 2)
        (Eventually.of_forall fun σ => ?_)).trans_eq (by simp)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((Window.abs_resample_le _ _ _ _).trans (hM' s)) 2
  have h3 := (h2.const_mul c).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨a, ha⟩ := eventually_atTop.mp (h3.and (eventually_ge_atTop 0))
  obtain ⟨b, hb⟩ := eventually_atTop.mp (eventually_subset_box {x})
  filter_upwards [eventually_ge_atTop (a + r₀), eventually_ge_atTop b] with r hr hr'
  have hxr : x ∈ box r := hb r hr' (Finset.mem_singleton_self x)
  refine (integral_resample_sq_le hg hxr X).trans ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hr.trans' (Nat.le_add_left _ _))
  have h4 := (ha k (by omega)).1.le
  have h5 := integral_prod (μ := sphereLaw N) (ν := ν.toMeasure)
    (fun p => resample β (box (k + r₀)) (probe β x X p.1) p.2 ^ 2)
    (integrable_prod ((continuous_resample_probe β _ x X).pow 2))
  rw [add_comm r₀ k, h5]
  exact h4

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
