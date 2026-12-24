module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Replace
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Newton

/-! The mean of the marked potential of a smooth source converges to a multiple of
its Newton potential, continuity/stiffness.md (4).  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open Filter MeasureTheory
open Color
open Mark (Axes)
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β A : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {e : Spin N}

theorem bulk_mul (c : ℝ) (R : ℕ) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (σ : SpinConfiguration N) :
    bulk β E R Q (fun y => c * g y) x σ = c * bulk β E R Q g x σ := by
  simp only [bulk, potential, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The part of the kernel which is subtracted in the potential. -/
def short (β : ℝ) (E : Axes N) (x y : Site) (σ : SpinConfiguration N) : ℝ :=
  amplitude E.p σ x * amplitude E.p σ y * covariance β 0 (amplitude E.p σ) x y

theorem ae_lift_pos (ht : LowerTail β E ν) (x : Site) :
    ∀ᵐ σ ∂ν.toMeasure, 0 < lift β E x σ := by
  have h : ν.toMeasure.real {σ | ¬ 0 < lift β E x σ} = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) measureReal_nonneg
    obtain ⟨t, h0, h⟩ := ht η hη
    rw [zero_add]
    refine (measureReal_mono fun σ hσ => ?_).trans (h x)
    exact .inl ((not_lt.mp hσ).trans h0.le)
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h

theorem measurable_covariance (hβ : 0 ≤ β) (x y : Site) : Measurable fun σ : SpinConfiguration N =>
    covariance β 0 (amplitude E.p σ) x y :=
  (measurable_correlation hβ 0 (Local.axisP E) x y).sub
    ((measurable_magnet hβ 0 (Local.axisP E) x).mul (measurable_magnet hβ 0 (Local.axisP E) y))

theorem abs_short_le (x y : Site) (σ : SpinConfiguration N) :
    |short β E x y σ| ≤ |covariance β 0 (amplitude E.p σ) x y| := by
  rw [short, abs_mul, abs_of_nonneg (mul_nonneg (amplitude_nonneg _ _ _) (amplitude_nonneg _ _ _))]
  exact mul_le_of_le_one_left (abs_nonneg _) (amplitude_mul_le_one (Local.axisP E) σ x y)

theorem integrable_covariance (hβ : 0 ≤ β) (x y : Site) :
    Integrable (fun σ => covariance β 0 (amplitude E.p σ) x y) ν.toMeasure := by
  refine Integrable.of_bound (measurable_covariance hβ x y).aestronglyMeasurable 2
    (.of_forall fun σ => ?_)
  have h := Frozen.frozenCovariance_mem hβ (Local.axisP E) 0 (Local.axisP E) σ x y
  have e1 : covariance β 0 (amplitude E.p σ) x y =
      Frozen.frozenCovariance β (Local.axisP E) 0 (Local.axisP E) σ x y := by
    rw [Frozen.frozenCovariance, zero_mul]
    rfl
  rw [e1, Real.norm_of_nonneg h.1]
  exact h.2

theorem integrable_short (hβ : 0 ≤ β) (x y : Site) :
    Integrable (short β E x y) ν.toMeasure := by
  refine (integrable_covariance (E := E) hβ x y).norm.mono' ?_ (.of_forall (abs_short_le x y))
  exact (((measurable_amplitude (Local.axisP E) x).mul (measurable_amplitude (Local.axisP E) y)).mul
    (measurable_covariance hβ x y)).aestronglyMeasurable

/-- The mean of the height times the potential at a site. -/
theorem integral_lift_mul (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (ht : LowerTail β E ν) {R : ℕ} (hR : 1 ≤ R) (Q : Finset Site) (g : Site → ℝ) (x : Site) :
    ∫ σ, lift β E x σ * bulk β E R Q g x σ ∂ν.toMeasure =
      (∑ y ∈ Q, g y * spinKernel ν (cross E).val (cross E).val (y - x) -
        ∑ y ∈ Q, g y * ∫ σ, short β E x y σ ∂ν.toMeasure) / (R:ℝ) ^ 2 := by
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have ik (y : Site) : Integrable (fun σ => kernel β 0 (amplitude E.p σ) x y) ν.toMeasure :=
    integrable_kernel hβ.le le_rfl (Local.axisP E) x y
  have is (y : Site) := integrable_short (E := E) (ν := ν) hβ.le x y
  have h1 : ∫ σ, lift β E x σ * bulk β E R Q g x σ ∂ν.toMeasure =
      ∫ σ, (∑ y ∈ Q, g y * (kernel β 0 (amplitude E.p σ) x y - short β E x y σ)) / (R:ℝ) ^ 2
        ∂ν.toMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_lift_pos ht x] with σ hσ
    have h0 : height β 0 (amplitude E.p σ) x ≠ 0 := hσ.ne'
    change height β 0 (amplitude E.p σ) x * (_ / (_ * height β 0 (amplitude E.p σ) x)) = _
    simp only [short, mul_comm (g _)]
    field_simp
  have i1 (y : Site) : Integrable (fun σ => g y * (kernel β 0 (amplitude E.p σ) x y -
      short β E x y σ)) ν.toMeasure := ((ik y).sub (is y)).const_mul _
  rw [h1, integral_div, integral_finsetSum _ fun y _ => i1 y, ← Finset.sum_sub_distrib]
  refine congrArg (· / (R:ℝ) ^ 2) (Finset.sum_congr rfl fun y _ => ?_)
  rw [integral_const_mul, integral_sub (ik y) (is y), mul_sub]
  exact congrArg (fun t => g y * t - _) (integral_kernel_eq hβ hν ha x y)

/-- The limit before the height is replaced by its mean. -/
theorem tendsto_lift_average (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (ht : LowerTail β E ν)
    (he : magnetization ν = spontaneousMagnetization N β • e.val) (hA : HasSpinAmplitude ν e A)
    {L M : ℕ} {f g : RealTest} (hf : Within M f) (hg : Within L g) :
    Tendsto (fun R : ℕ => ∑ x ∈ box (M * R), sample R f x *
      (∫ σ, lift β E x σ * bulk β E R (box (L * R)) (sample R g) x σ ∂ν.toMeasure) / (R:ℝ) ^ 3)
        atTop (𝓝 (A * newtonPair f g)) := by
  obtain ⟨S, hS⟩ := shortRange hβ hν ha
  obtain ⟨B, hB, hfB⟩ := exists_sample_le f
  obtain ⟨B', hB', hgB⟩ := exists_sample_le g
  let err (R : ℕ) : ℝ := (∑ x ∈ box (M * R), sample R f x * ∑ y ∈ box (L * R), sample R g y *
    ∫ σ, short β E x y σ ∂ν.toMeasure) / (R:ℝ) ^ 5
  have h1 : Tendsto err atTop (𝓝 0) := by
    have h2 : Tendsto (fun R : ℕ => (2 * M + 1) ^ 3 * (B * (B' * S)) * ((R:ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      have h := ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop
        (R := ℝ))).inv_tendsto_atTop.const_mul ((2 * (M:ℝ) + 1) ^ 3 * (B * (B' * S)))
      rw [mul_zero] at h
      exact h
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hR0 : (0:ℝ) < R := by exact_mod_cast hR
    have hs (x y : Site) : |∫ σ, short β E x y σ ∂ν.toMeasure| ≤
        ∫ σ, |covariance β 0 (amplitude E.p σ) x y| ∂ν.toMeasure :=
      (abs_integral_le_integral_abs).trans (integral_mono (integrable_short hβ.le x y).abs
        (integrable_covariance hβ.le x y).abs (abs_short_le x y))
    have h3 (x : Site) : |sample R f x * ∑ y ∈ box (L * R), sample R g y *
        ∫ σ, short β E x y σ ∂ν.toMeasure| ≤ B * (B' * S) := by
      rw [abs_mul]
      refine mul_le_mul (hfB R x) ?_ (abs_nonneg _) hB
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun y _ => ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left (hS x (box (L * R))) hB'))
      rw [abs_mul]
      exact mul_le_mul (hgB R y) (hs x y) (abs_nonneg _) hB'
    have hS0 : 0 ≤ S := by simpa using hS 0 ∅
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < R ^ 5), div_le_iff₀ (by positivity)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine ((Finset.sum_le_card_nsmul _ _ _ fun x _ => h3 x).trans_eq (nsmul_eq_mul _ _)).trans ?_
    refine (mul_le_mul_of_nonneg_right (box_card_le M hR) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h4 := (tendsto_pair_sum hβ hν ha he hA hf hg).sub h1
  rw [sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  change _ / _ - _ / _ = _
  rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_lift_mul hβ hν ha ht hR]
  have h5 : ∑ y ∈ box (L * R), sample R f x * sample R g y *
      spinKernel ν (cross E).val (cross E).val (y - x) = sample R f x *
        ∑ y ∈ box (L * R), sample R g y * spinKernel ν (cross E).val (cross E).val (y - x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
  rw [h5, ← mul_sub]
  field_simp

/-- The mean of the potential converges to the Newton potential of the source. -/
theorem meanLimit (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (hm : Moments β E ν) (hn : Energy β E ν) (ht : LowerTail β E ν)
    (he : magnetization ν = spontaneousMagnetization N β • e.val) (hA : HasSpinAmplitude ν e A) :
    MeanLimit β E ν A := by
  intro L M f g hg hf
  let a := ⟪E.p, magnetization ν⟫_ℝ
  have ha0 : 0 < a := ha.positive
  obtain ⟨B, hB, hfB⟩ := exists_sample_le f
  obtain ⟨B', hB', hgB⟩ := exists_sample_le g
  have hb : 0 < B' + 1 := by positivity
  obtain ⟨m, C, hU⟩ := exists_rough hm hn L
  let u (R : ℕ) (x : Site) (σ : SpinConfiguration N) := bulk β E R (box (L * R)) (sample R g) x σ
  let w (R : ℕ) (y : Site) : ℝ := (B' + 1)⁻¹ * sample R g y
  have hsource (R : ℕ) : Source L R (box (L * R)) (w R) := ⟨subset_rfl, fun x => by
    rw [abs_mul, abs_inv, abs_of_pos hb, inv_mul_le_iff₀ hb, mul_one]
    exact (hgB R x).trans (lt_add_one _).le⟩
  have hu (R : ℕ) (x : Site) (σ : SpinConfiguration N) :
      u R x σ = (B' + 1) * bulk β E R (box (L * R)) (w R) x σ := by
    change _ = (B' + 1) * bulk β E R (box (L * R)) (fun y => (B' + 1)⁻¹ * sample R g y) x σ
    rw [bulk_mul, mul_inv_cancel_left₀ hb.ne']
  have havg (R : ℕ) (F : Site → ℝ) : average M R f (fun x => (B' + 1) * F x) =
      (B' + 1) * average M R f F := by
    simp only [average, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  have h1 : Tendsto (fun R : ℕ => ∫ σ, average M R f (fun x => lift β E x σ * u R x σ) ∂ν.toMeasure -
      a * ∫ σ, average M R f (fun x => u R x σ) ∂ν.toMeasure) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [ergodicReplacement hβ hν ha hm hn ht L M 1 le_rfl f hf (η / (2 * (B' + 1)))
      (by positivity), eventually_ge_atTop 1] with R hR hR1
    have hrough := hU R hR1 _ _ (hsource R)
    have hl (x : Site) : Moderate ν.toMeasure (fun q => 1 ^ q) (lift β E x) :=
      Moderate.of_bound (measurable_height_axis hβ.le E.norm_p x).aestronglyMeasurable
        (.of_forall fun σ => by
          have h2 := height_mem hβ.le E.norm_p σ x
          rw [lift, abs_of_nonneg h2.1]
          exact h2.2)
    have i1 := (average_moderate (M := M) hB (hfB R) hR1 fun x =>
      (hl x).mul (hrough.field x)).integrable_one
    have i2 := (average_moderate (M := M) hB (hfB R) hR1 hrough.field).integrable_one
    have h2 := hR _ _ (hsource R)
    simp only [pow_one] at h2
    have e1 (σ : SpinConfiguration N) : average M R f (fun x => lift β E x σ * u R x σ) =
        (B' + 1) * average M R f fun x =>
          lift β E x σ * bulk β E R (box (L * R)) (w R) x σ := by
      rw [← havg]
      refine congrArg _ (funext fun x => ?_)
      rw [hu]
      ring
    have e2 (σ : SpinConfiguration N) : average M R f (fun x => u R x σ) =
        (B' + 1) * average M R f fun x => bulk β E R (box (L * R)) (w R) x σ := by
      rw [← havg]
      exact congrArg _ (funext fun x => hu R x σ)
    simp only [e1, e2]
    rw [integral_const_mul, integral_const_mul, dist_zero_right, Real.norm_eq_abs,
      mul_left_comm, ← mul_sub, ← integral_const_mul, ← integral_sub i1 (i2.const_mul a), abs_mul,
      abs_of_pos hb]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans h2)
      hb.le) ?_
    have : (B' + 1) * (η / (2 * (B' + 1))) = η / 2 := by field_simp
    rw [this]
    exact half_lt_self hη
  have h2 : Tendsto (fun R : ℕ => ∫ σ, average M R f (fun x => lift β E x σ * u R x σ) ∂ν.toMeasure)
      atTop (𝓝 (A * newtonPair f g)) := by
    refine (tendsto_lift_average hβ hν ha ht he hA hf hg).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with R hR1
    have hrough := hU R hR1 _ _ (hsource R)
    have hl (x : Site) : Integrable (fun σ => lift β E x σ * u R x σ) ν.toMeasure := by
      have hl' : Moderate ν.toMeasure (fun q => 1 ^ q) (lift β E x) :=
        Moderate.of_bound (measurable_height_axis hβ.le E.norm_p x).aestronglyMeasurable
          (.of_forall fun σ => by
            have h2 := height_mem hβ.le E.norm_p σ x
            rw [lift, abs_of_nonneg h2.1]
            exact h2.2)
      refine ((hl'.mul (hrough.field x)).integrable_one.const_mul (B' + 1)).congr
        (.of_forall fun σ => ?_)
      change _ = lift β E x σ * u R x σ
      rw [hu]
      ring
    simp only [average]
    rw [integral_div, integral_finsetSum _ fun x _ => (hl x).const_mul _, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_const_mul]
  have h3 := (h2.sub h1).const_mul a⁻¹
  rw [sub_zero] at h3
  refine Tendsto.congr (fun R => ?_) (h3.trans_eq (congrArg 𝓝 ?_))
  · rw [sub_sub_cancel, inv_mul_cancel_left₀ ha0.ne']
  · change a⁻¹ * (A * newtonPair f g) = A / a * newtonPair f g
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
