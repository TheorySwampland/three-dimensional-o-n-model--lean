module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.View
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Variance
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Concave
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Variance

/-! The variance bound for smooth readings and smooth concave potentials, by
polynomial approximation with derivatives, uniform-phase-diagram/center/sign.md,
lines 95 and 121–127. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open Filter MeasureTheory MvPolynomial LeeYang PhaseDiagram Metric
open Projection (Poly ev visible outside continuous_ev visible_pderiv)
open Window (tendsto_mean tendsto_of_abs_le)
open scoped Topology

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}

theorem continuous_potential (M : Model I E a) (i : I) :
    Continuous fun σ : I → Spin N => M.potential i (view a (σ i)) :=
  (M.smooth i).continuousOn.comp_continuous (continuous_view.comp (continuous_apply i))
    fun σ => M.ball_subset i (mem_closedBall_zero_iff.mpr (norm_view_le (σ i)))

theorem continuous_action (M : Model I E a) : Continuous M.action := by
  have h1 (i : I) : Continuous fun σ : I → Spin N => view a (σ i) :=
    continuous_view.comp (continuous_apply i)
  have h2 (i : I) : Continuous fun σ : I → Spin N => (σ i).val a :=
    (continuous_apply i).comp continuous_hidden
  exact (continuous_finsetSum _ fun e _ => ((h1 _).inner ((M.matrix e).continuous.comp (h1 _))).add
    (continuous_const.mul ((h2 _).mul (h2 _)))).add
      (continuous_finsetSum _ fun i _ => continuous_potential M i)

theorem continuous_smooth {F : (I → View a) → ℝ} (hF : IsSmooth F) :
    Continuous fun σ : I → Spin N => F (views a σ) := by
  obtain ⟨O, _, hB, hf⟩ := hF
  exact hf.continuousOn.comp_continuous continuous_views fun σ => hB fun i => norm_view_le (σ i)

variable [DecidableEq I]

theorem continuous_slope {F : (I → View a) → ℝ} (hF : IsSmooth F) (i : I) (d : View a) :
    Continuous fun σ : I → Spin N => slope F i (views a σ) d := by
  obtain ⟨O, hO, hB, hf⟩ := hF
  have h1 : ContinuousOn (fun z => fderiv ℝ F z (ContinuousLinearMap.single ℝ
      (fun _ => View a) i d)) O :=
    (hf.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  exact h1.comp_continuous continuous_views fun σ => hB fun i => norm_view_le (σ i)

omit [Fintype I] [DecidableEq I] in
theorem exists_bound {F : (I → Spin N) → ℝ} (hF : Continuous F) : ∃ K, ∀ σ, |F σ| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨K, fun σ => hK σ (Set.mem_univ σ)⟩

/-- The variance bound with positive weights at all sites. -/
theorem covariance_smooth (hab : a ≠ b) (M : Model I E a) {c : I → ℝ} (hc : ∀ i, 0 < c i)
    (T : Table M.table c) {F : (I → View a) → ℝ} (hF : IsSmooth F) :
    covariance M.action (fun σ => F (views a σ)) (fun σ => F (views a σ)) ≤
      ∑ i, (c i)⁻¹ * mean M.action (fun σ => (σ i).val a * load c (hidden a σ) *
        ‖slope F i (views a σ)‖ ^ 2) := by
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hδ (n) : 0 < δ n := by positivity
  have hδ1 (n) : δ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hδt : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose P hP using fun (n : ℕ) (i : I) => approx_two (M.isOpen_domain i)
    (isCompact_closedBall (0 : View a) 1) (M.ball_subset i) (M.smooth i) (hδ n)
  choose Q hQv hQ using fun n : ℕ => exists_visible hF (hδ n)
  let κ (n : ℕ) : ℝ := Fintype.card {k : Fin N // k ≠ a} * δ n
  have hκt : Tendsto κ atTop (𝓝 0) := by
    have h := hδt.const_mul (Fintype.card {k : Fin N // k ≠ a} : ℝ)
    rwa [mul_zero] at h
  have hκ (n) : 0 ≤ κ n := mul_nonneg (Nat.cast_nonneg _) (hδ n).le
  let H (n : ℕ) : (I → Spin N) → ℝ := ev (hiddenPoly a M.table + M.poly (P n))
  have hHc (n) : Continuous (H n) := continuous_ev _
  have hH (n : ℕ) (σ : I → Spin N) : |H n σ - M.action σ| ≤ Fintype.card I * δ n := by
    have h1 : H n σ - M.action σ =
        ∑ i, (value (P n i) (view a (σ i)) - M.potential i (view a (σ i))) := by
      change ev _ σ - _ = _
      rw [M.ev_poly, Model.action, Finset.sum_sub_distrib]
      ring
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (δ n)
      fun i _ => ?_).trans_eq (by simp))
    exact (hP n i _ (mem_closedBall_zero_iff.mpr (norm_view_le (σ i)))).1
  have hAc := continuous_action M
  obtain ⟨K, hK⟩ := exists_bound hAc
  have hHb (n) (σ : I → Spin N) : |H n σ| ≤ K + Fintype.card I := by
    have h1 := abs_add_le (H n σ - M.action σ) (M.action σ)
    rw [sub_add_cancel] at h1
    have h2 := mul_le_mul_of_nonneg_left (hδ1 n) (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
    linarith only [h1, hH n σ, hK σ, h2]
  have hHt (σ : I → Spin N) : Tendsto (fun n => H n σ) atTop (𝓝 (M.action σ)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero_norm (hH · σ) (by simpa using hδt.const_mul (Fintype.card I : ℝ))
  have lim {G : (I → Spin N) → ℝ} {Gs : ℕ → (I → Spin N) → ℝ} (h1 : ∀ n, Continuous (Gs n))
      (h2 : ∃ B, ∀ n σ, |Gs n σ| ≤ B) (h3 : ∀ σ, Tendsto (fun n => Gs n σ) atTop (𝓝 (G σ))) :
      Tendsto (fun n => mean (H n) (Gs n)) atTop (𝓝 (mean M.action G)) := by
    obtain ⟨B, hB⟩ := h2
    exact tendsto_mean hHc h1 hAc hHb hB hHt h3
  have near {G : (I → Spin N) → ℝ} {Gs : ℕ → (I → Spin N) → ℝ} (hG : Continuous G)
      (h : ∀ n σ, |Gs n σ - G σ| ≤ δ n) : (∃ B, 0 ≤ B ∧ ∀ n σ, |Gs n σ| ≤ B) ∧
        ∀ σ, Tendsto (fun n => Gs n σ) atTop (𝓝 (G σ)) := by
    obtain ⟨B, hB⟩ := exists_bound hG
    refine ⟨⟨|B| + 1, by positivity, fun n σ => ?_⟩, fun σ => tendsto_of_abs_le (h · σ)⟩
    have h1 := abs_add_le (Gs n σ - G σ) (G σ)
    rw [sub_add_cancel] at h1
    linarith only [h1, h n σ, hδ1 n, hB σ, le_abs_self B]
  obtain ⟨⟨B, hB0, hB⟩, hQt⟩ := near (Gs := fun n => ev (Q n)) (continuous_smooth hF)
    fun n σ => (hQ n σ).1
  have t1 : Tendsto (fun n => covariance (H n) (ev (Q n)) (ev (Q n))) atTop
      (𝓝 (covariance M.action (fun σ => F (views a σ)) (fun σ => F (views a σ)))) := by
    have h1 := lim (fun n => continuous_ev (Q n)) ⟨B, hB⟩ hQt
    have h2 := lim (Gs := fun n σ => ev (Q n) σ * ev (Q n) σ)
      (fun n => (continuous_ev (Q n)).mul (continuous_ev (Q n)))
      ⟨B * B, fun n σ => by
        rw [abs_mul]
        exact mul_le_mul (hB n σ) (hB n σ) (abs_nonneg _) hB0⟩ fun σ => (hQt σ).mul (hQt σ)
    exact h2.sub (h1.mul h1)
  let w (i : I) (σ : I → Spin N) : ℝ := (σ i).val a * load c (hidden a σ)
  have hw (i : I) : Continuous (w i) :=
    ((continuous_apply i).comp continuous_hidden).mul ((continuous_load c).comp continuous_hidden)
  have t2 (i : I) : Tendsto (fun n => (c i - κ n * ∑ j, c j)⁻¹ * ∑ k ∈ outside a a, mean (H n)
      (fun σ => w i σ * ev (pderiv (i, k) (Q n)) σ ^ 2)) atTop
        (𝓝 ((c i)⁻¹ * mean M.action (fun σ => w i σ * ‖slope F i (views a σ)‖ ^ 2))) := by
    have h1 : Tendsto (fun n => (c i - κ n * ∑ j, c j)⁻¹) atTop (𝓝 (c i)⁻¹) := by
      have h2 : Tendsto (fun n => c i - κ n * ∑ j, c j) atTop (𝓝 (c i)) := by
        simpa using (hκt.mul_const (∑ j, c j)).const_sub (c i)
      exact h2.inv₀ (hc i).ne'
    have h2 : mean M.action (fun σ => w i σ * ‖slope F i (views a σ)‖ ^ 2) =
        ∑ k : {k : Fin N // k ≠ a}, mean M.action (fun σ => w i σ *
          slope F i (views a σ) (EuclideanSpace.single k 1) ^ 2) := by
      have h3 (k : {k : Fin N // k ≠ a}) : Continuous fun σ : I → Spin N => w i σ *
          slope F i (views a σ) (EuclideanSpace.single k 1) ^ 2 :=
        (hw i).mul ((continuous_slope hF i _).pow 2)
      have h4 (k : {k : Fin N // k ≠ a}) : Integrable (fun σ : I → Spin N => w i σ *
          slope F i (views a σ) (EuclideanSpace.single k 1) ^ 2 * Real.exp (M.action σ))
            (prior I N) := integrable_of_continuous ((h3 k).mul hAc.rexp)
      simp only [mean, norm_functional_sq, Finset.mul_sum, Finset.sum_mul]
      rw [integral_finsetSum _ fun k _ => h4 k, Finset.sum_div]
    rw [h2]
    simp only [sum_visible]
    refine h1.mul (tendsto_finsetSum _ fun k _ => ?_)
    obtain ⟨⟨B, hB0, hB⟩, hDt⟩ := near (Gs := fun n => ev (pderiv (i, k.val) (Q n)))
      (continuous_slope hF i (EuclideanSpace.single k 1)) fun n σ => (hQ n σ).2 i k
    obtain ⟨W, hW⟩ := exists_bound (hw i)
    refine lim (fun n => (hw i).mul ((continuous_ev _).pow 2)) ⟨W * B ^ 2, fun n σ => ?_⟩
      fun σ => ((hDt σ).pow 2).const_mul _
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hW σ) (pow_le_pow_left₀ (abs_nonneg _) (hB n σ) 2) (by positivity)
      ((abs_nonneg _).trans (hW σ))
  have h1 : ∀ᶠ n in atTop, ∀ i, κ n * ∑ j, c j < c i := eventually_all.mpr fun i => by
    have h2 : Tendsto (fun n => κ n * ∑ j, c j) atTop (𝓝 0) := by
      simpa using hκt.mul_const (∑ j, c j)
    exact h2.eventually_lt_const (hc i)
  refine le_of_tendsto_of_tendsto t1 (tendsto_finsetSum _ fun i _ => t2 i) ?_
  filter_upwards [h1] with n hn
  refine covariance_poly hab T M.table_nonneg M.table_symm hc (hκ n) hn (M.poly_visible (P n))
    (M.curved_poly (P n) fun i z hz d => ?_) (hQv n)
  exact bend_le (M.isOpen_domain i) (M.ball_subset i) (M.smooth i) (M.concave i) hz
    (hP n i z hz).2 d

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
