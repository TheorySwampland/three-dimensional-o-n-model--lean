module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Marginal
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! One coordinate, moderate.md, section 四: a reading `q` whose product with the primitive
`B` of `p` is the primitive of `q * p` is constant where `B` has a positive lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory Set Function

theorem line_zero_right {φ : ℝ → ℝ} (hφ : Continuous φ) {C s t : ℝ} (hst : s ≤ t)
    (h : ∀ y ∈ Icc s t, |φ y| ≤ C * |∫ x in s..y, (|φ x|)|) : φ t = 0 := by
  have h1 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun y => ∫ x in s..y, |φ x|) (f' := fun y => |φ y|) (K := C) (a := s) (b := t)
    (intervalIntegral.continuous_primitive (fun _ _ => hφ.abs.intervalIntegrable _ _)
      s).continuousOn
    (fun x _ => (hφ.abs.integral_hasStrictDerivAt s x).hasDerivAt.hasDerivWithinAt)
    intervalIntegral.integral_same
    (fun x hx => by
      simpa only [Real.norm_eq_abs, abs_abs] using h x (Ico_subset_Icc_self hx))
  have h2 := h t ⟨hst, le_rfl⟩
  rw [h1 t ⟨hst, le_rfl⟩, abs_zero, mul_zero] at h2
  exact abs_nonpos_iff.1 h2

/-- The Grönwall lemma from a zero `s` to either side. -/
theorem line_zero {φ : ℝ → ℝ} (hφ : Continuous φ) {C s t : ℝ}
    (h : ∀ y ∈ uIcc s t, |φ y| ≤ C * |∫ x in s..y, (|φ x|)|) : φ t = 0 := by
  rcases le_total s t with hst | hst
  · exact line_zero_right hφ hst fun y hy => h y (by rwa [uIcc_of_le hst])
  · have h1 := line_zero_right (φ := fun x => φ (-x)) (C := C) (hφ.comp continuous_neg)
      (neg_le_neg hst) fun y hy => by
        have h2 := h (-y) (by
          rw [uIcc_of_ge hst]; exact ⟨le_neg.1 hy.2, neg_le.1 hy.1⟩)
        rwa [intervalIntegral.integral_comp_neg (fun x => |φ x|), neg_neg,
          intervalIntegral.integral_symm, abs_neg]
    simpa only [neg_neg] using h1

/-- The line lemma: the quotient of the two primitives is constant. -/
theorem exists_const {p q B Φ : ℝ → ℝ} {K : ℝ} (hp : Integrable p) (hK : ∀ y, |p y| ≤ K)
    (hq : Integrable fun y => q y * p y) (hΦ : Continuous Φ) (hT : OrdConnected {y | 0 < Φ y})
    (h1 : ∀ᵐ y ∂uniform, B y = -∫ x in y..1, p x)
    (h2 : ∀ᵐ y ∂uniform, q y * B y = -∫ x in y..1, q x * p x)
    (h3 : ∀ᵐ y ∂uniform, Φ y ≤ B y) :
    ∃ g, ∀ᵐ y ∂uniform, 0 < Φ y → q y = g := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have cont {r : ℝ → ℝ} (hr : Integrable r) : Continuous fun y => -∫ x in y..1, r x := by
    have h := intervalIntegral.continuous_primitive
      (fun a b => hr.intervalIntegrable (a := a) (b := b)) 1
    refine h.congr fun y => ?_
    rw [intervalIntegral.integral_symm]
  have diff {r : ℝ → ℝ} (hr : Integrable r) (s y : ℝ) :
      (-∫ x in y..1, r x) - (-∫ x in s..1, r x) = ∫ x in s..y, r x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hr.intervalIntegrable (a := s) (b := y))
      hr.intervalIntegrable]
    ring
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun y => -∫ x in y..1, p x := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℝ, γ = fun y => -∫ x in y..1, q x * p x := ⟨_, rfl⟩
  have cb : Continuous b := hb ▸ cont hp
  have cγ : Continuous γ := hγ ▸ cont hq
  have db (s y : ℝ) : b y - b s = ∫ x in s..y, p x := by rw [hb]; exact diff hp s y
  have dγ (s y : ℝ) : γ y - γ s = ∫ x in s..y, q x * p x := by rw [hγ]; exact diff hq s y
  replace h1 : ∀ᵐ y ∂uniform, B y = b y := by rw [hb]; exact h1
  replace h2 : ∀ᵐ y ∂uniform, q y * B y = γ y := by rw [hγ]; exact h2
  have hle : ∀ y ∈ Icc (-1 : ℝ) 1, Φ y ≤ b y := by
    have h := Measure.eqOn_Icc_of_ae_eq (μ := volume) (a := (-1 : ℝ)) (b := 1)
      (f := fun y => max (Φ y) (b y)) (g := b) (by norm_num) (by
        rw [← restrict_Ioc_eq_restrict_Icc]
        refine ae_uniform.1 ?_
        filter_upwards [h1, h3] with y e1 e3 using max_eq_right (e1 ▸ e3))
      (hΦ.max cb).continuousOn cb.continuousOn
    exact fun y hy => max_eq_right_iff.1 (h hy)
  by_cases hT0 : ∃ s ∈ Icc (-1 : ℝ) 1, 0 < Φ s
  swap
  · exact ⟨0, uniform_mem.mono fun y hy hp => absurd ⟨y, Ioc_subset_Icc_self hy, hp⟩ hT0⟩
  obtain ⟨s, hs, hs0⟩ := hT0
  have hbs : 0 < b s := hs0.trans_le (hle s hs)
  have cφ : Continuous fun y => γ y - γ s / b s * b y := cγ.sub (continuous_const.mul cb)
  have key : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < Φ t → γ t - γ s / b s * b t = 0 := by
    intro t ht ht0
    obtain ⟨m, hm, hmin⟩ := isCompact_uIcc.exists_isMinOn (s := uIcc s t) nonempty_uIcc
      hΦ.continuousOn
    have hm0 : 0 < Φ m := hT.uIcc_subset hs0 ht0 hm
    refine line_zero cφ (C := K / Φ m) (s := s) fun y hy => ?_
    have hsy : uIcc s y ⊆ uIcc s t := uIcc_subset_uIcc_left hy
    have hs1 : uIcc s t ⊆ Icc (-1 : ℝ) 1 := ordConnected_Icc.uIcc_subset hs ht
    have e1 : γ y - γ s / b s * b y = ∫ x in s..y, (q x * p x - γ s / b s * p x) := by
      rw [intervalIntegral.integral_sub hq.intervalIntegrable
        (hp.const_mul _).intervalIntegrable, intervalIntegral.integral_const_mul, ← db, ← dγ]
      field_simp
      ring
    have hsub : uIoc s y ⊆ Ioc (-1 : ℝ) 1 := fun x hx =>
      ⟨(le_min hs.1 (hs1 hy).1).trans_lt hx.1, hx.2.trans (max_le hs.2 (hs1 hy).2)⟩
    have e2 : ∀ᵐ x ∂volume.restrict (uIoc s y),
        ‖q x * p x - γ s / b s * p x‖ ≤ K / Φ m * |γ x - γ s / b s * b x| := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_uniform.1 h1),
        ae_restrict_of_ae_restrict_of_subset hsub (ae_uniform.1 h2),
        ae_restrict_mem measurableSet_uIoc] with x f1 f2 hx
      have hx' : x ∈ uIcc s t := hsy (uIoc_subset_uIcc hx)
      have f3 : Φ m ≤ b x := (hmin hx').trans (hle x (hs1 hx'))
      rw [← f2, f1, ← sub_mul, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (hm0.trans_le f3), div_mul_eq_mul_div, le_div_iff₀ hm0]
      calc |q x - γ s / b s| * |p x| * Φ m ≤ |q x - γ s / b s| * K * b x := by
            gcongr
            exact hK x
        _ = K * (|q x - γ s / b s| * b x) := by ring
    have e3 := intervalIntegral.norm_integral_le_abs_of_norm_le e2
      ((continuous_const.mul cφ.abs).intervalIntegrable _ _)
    rw [e1]
    rwa [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (div_nonneg hK0 hm0.le)] at e3
  refine ⟨γ s / b s, ?_⟩
  filter_upwards [uniform_mem, h1, h2] with y hy f1 f2 h0
  have hy' := Ioc_subset_Icc_self hy
  have f3 := key y hy' h0
  rw [← f2, f1, ← sub_mul] at f3
  exact sub_eq_zero.1 ((mul_eq_zero.1 f3).resolve_right (h0.trans_le (hle y hy')).ne')

theorem integrable_indicator_uniform {f : ℝ → ℝ} (hf : Integrable f uniform) :
    Integrable ((Ioc (-1 : ℝ) 1).indicator f) :=
  (integrable_indicator_iff measurableSet_Ioc).2
    ((integrable_smul_measure (by simp) (by simp)).1 hf)

variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  {S : Finset (I × C)} {κ : I × C} {D : Data I C} {ρ : Table I C → ℝ} {floor : I → Table I C → ℝ}

theorem ae_update {p : Table I C → Prop} (κ : I × C) (h : ∀ᵐ z ∂base I C, p z) :
    ∀ᵐ z ∂base I C, ∀ᵐ y ∂uniform, p (update z κ y) :=
  Measure.ae_ae_of_ae_prod ((update_preserving κ).quasiMeasurePreserving.ae h)

theorem integrable_update (κ : I × C) {f : Table I C → ℝ} (hf : Integrable f (base I C)) :
    Integrable (fun p : Table I C × ℝ => f (update p.1 κ p.2)) ((base I C).prod uniform) :=
  ((update_preserving κ).integrable_comp hf.aestronglyMeasurable).2 hf

theorem integral_update (κ : I × C) {f : Table I C → ℝ} (hf : Integrable f (base I C)) :
    ∫ z, ∫ y, f (update z κ y) ∂uniform ∂base I C = ∫ z, f z ∂base I C := by
  rw [← integral_prod _ (integrable_update κ hf), ← (update_preserving κ).map_eq,
    integral_map (measurable_update_pair κ).aemeasurable, (update_preserving κ).map_eq]
  rw [(update_preserving κ).map_eq]
  exact hf.aestronglyMeasurable

/-- The average over the coordinate `κ` of the average outside `S` and `κ`. -/
theorem integral_marginal_update (hκ : κ ∉ S) {f : Table I C → ℝ} {z : Table I C}
    (hf : Integrable (fun u => f (S.piecewise z u)) (base I C)) :
    ∫ y, marginal (insert κ S) f (update z κ y) ∂uniform = marginal S f z := by
  simp only [marginal, piecewise_insert_update, S.update_piecewise_of_notMem _ _ hκ]
  rw [← integral_update κ hf]
  exact integral_integral_swap (f := fun y u => f (S.piecewise z (update u κ y)))
    (integrable_update κ hf).swap

theorem continuous_marginal {f : Table I C → ℝ} (hf : Continuous f) {K : ℝ} 
    (hK : ∀ z, |f z| ≤ K) (S : Finset (I × C)) : Continuous (marginal S f) := by
  have h (u : Table I C) : Continuous fun z : Table I C => S.piecewise z u :=
    continuous_pi fun i => by
      by_cases hi : i ∈ S
      · simpa only [S.piecewise_eq_of_mem _ _ hi] using continuous_apply i
      · simpa only [S.piecewise_eq_of_notMem _ _ hi] using continuous_const
  exact continuous_of_dominated (bound := fun _ => K)
    (fun z => (hf.measurable.comp
      ((measurable_piecewise S).comp measurable_prodMk_left)).aestronglyMeasurable)
    (fun z => ae_of_all _ fun u => hK _) (integrable_const K) (ae_of_all _ fun u => hf.comp (h u))

omit [Fintype I] in
theorem Inside.zero {z u : Table I C} (h : Inside (S.piecewise z u)) :
    Inside (S.piecewise z 0) := fun i => by
  refine (Finset.sum_le_sum fun k _ => ?_).trans_lt (h i)
  by_cases hk : (i, k) ∈ S
  · simp only [S.piecewise_eq_of_mem _ _ hk, le_refl]
  · rw [S.piecewise_eq_of_notMem _ _ hk, S.piecewise_eq_of_notMem _ _ hk, Pi.zero_apply]
    simpa using sq_nonneg (u (i, k))

omit [Fintype I] in
theorem Inside.shrink {v : Table I C} {s t : ℝ} (h : Inside (update v κ s)) (hs : t ^ 2 ≤ s ^ 2) :
    Inside (update v κ t) := fun i => by
  refine (Finset.sum_le_sum fun k _ => ?_).trans_lt (h i)
  by_cases hk : (i, k) = κ
  · simpa only [hk, update_self] using hs
  · simp only [update_of_ne hk, le_refl]

omit [Fintype I] in
/-- Along one coordinate the points inside the balls form an interval. -/
theorem ordConnected_inside (z : Table I C) :
    OrdConnected {y | Inside ((insert κ S).piecewise (update z κ y) 0)} := by
  simp only [piecewise_insert_update]
  refine ⟨fun y hy y' hy' t ht => ?_⟩
  rcases le_total 0 t with h0 | h0
  · exact Inside.shrink hy' (pow_le_pow_left₀ h0 ht.2 2)
  · exact Inside.shrink hy (by nlinarith [ht.1])

omit [DecidableEq I] [DecidableEq C] in
theorem base_pos {U : Set (Table I C)} (hU : IsOpen U) (h0 : 0 ∈ U) : 0 < base I C U := by
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 hU 0 h0
  have hr1 : 0 < min r 1 := lt_min hr one_pos
  refine lt_of_lt_of_le ?_ (measure_mono ((Metric.ball_subset_ball (min_le_left r 1)).trans hs))
  rw [base, Measure.pi_ball _ _ hr1]
  refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun κ _ => ?_)
  have h : Metric.ball (0 : ℝ) (min r 1) ⊆ Ioc (-1) 1 := by
    rw [Real.ball_eq_Ioo]
    exact fun x hx => ⟨by linarith [hx.1, min_le_right r 1], by linarith [hx.2, min_le_right r 1]⟩
  rw [Pi.zero_apply, uniform, smul_apply, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    inter_eq_left.2 h, Real.volume_ball]
  simp [hr]

omit [DecidableEq I] [DecidableEq C] in
theorem Density.floor_bounded (hρ : Density D ρ floor) (hm : ∀ i z, D.mag i z ≤ 1) (i : I) :
    ∃ K, ∀ z, |floor i z| ≤ K := by
  obtain ⟨K, hK⟩ := hρ.bounded
  refine ⟨K, fun z => ?_⟩
  rw [abs_of_nonneg (hρ.floor_nonneg i z)]
  exact (hρ.floor_le i z).trans
    ((mul_le_of_le_one_right (hρ.nonneg z) (hm i z)).trans (hK z))

/-- The averaged lower bound is positive exactly when the kept part lies inside the balls. -/
theorem Density.floor_fiber (hρ : Density D ρ floor) (hm : ∀ i z, D.mag i z ≤ 1) (i : I)
    (z : Table I C) : 0 < marginal S (floor i) z ↔ Inside (S.piecewise z 0) := by
  have c1 : Continuous fun u : Table I C => floor i (S.piecewise z u) := by
    refine (hρ.continuous_floor i).comp (continuous_pi fun j => ?_)
    by_cases hj : j ∈ S
    · simpa only [S.piecewise_eq_of_mem _ _ hj] using continuous_const
    · simpa only [S.piecewise_eq_of_notMem _ _ hj] using continuous_apply j
  obtain ⟨K, hK⟩ := hρ.floor_bounded hm i
  have h1 := integral_pos_iff_support_of_nonneg (μ := base I C)
    (f := fun u => floor i (S.piecewise z u)) (fun u => hρ.floor_nonneg i _)
    (Integrable.of_bound c1.measurable.aestronglyMeasurable K (ae_of_all _ fun u => hK _))
  refine h1.trans ⟨fun h => ?_, fun h => base_pos (isOpen_ne.preimage c1)
    (hρ.floor_pos i _ h).ne'⟩
  obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero h.ne'
  refine (hρ.inside _ fun h0 => hu ?_).zero (u := u)
  have h2 := hρ.floor_le i (S.piecewise z u)
  rw [h0, zero_mul] at h2
  exact h2.antisymm (hρ.floor_nonneg i _)

theorem Density.fiber_inside (hρ : Density D ρ floor) {z : Table I C} (h : marginal S ρ z ≠ 0) :
    Inside (S.piecewise z 0) := by
  by_contra h0
  refine h (integral_eq_zero_of_ae (ae_of_all _ fun u => ?_))
  by_contra h1
  exact h0 (hρ.inside _ h1).zero

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
