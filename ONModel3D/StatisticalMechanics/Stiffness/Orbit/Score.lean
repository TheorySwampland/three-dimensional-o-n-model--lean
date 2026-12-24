module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Uniform
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Limit

/-! The conditional dispersion of the first variation of a half energy, given the
plane, converges in probability to a constant. It is the second derivative of
the logarithm of the conditional weight, continuity/orbit-score.md, section 3,
before (10). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {Ω : Type*} {m : MeasurableSpace Ω} [TopologicalSpace Ω] [CompactSpace Ω]
  [mΩ : MeasurableSpace Ω] [BorelSpace Ω] [StandardBorelSpace Ω] {ν : Measure Ω}
  [IsProbabilityMeasure ν]


theorem abs_le_of_deriv {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 = 0) {B r : ℝ}
    {n : ℕ} (hB : 0 ≤ B) (hb : ∀ t, 0 ≤ t → t ≤ r → |f' t| ≤ B * t ^ n) {t : ℝ} (ht : 0 ≤ t)
    (hr : t ≤ r) : |f t| ≤ B * t ^ (n + 1) := by
  have h1 := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := B * t ^ n) (f := f)
    (fun s _ => (hd s).hasDerivWithinAt) (fun s (hs : s ∈ Icc 0 t) =>
      (hb s hs.1 (hs.2.trans hr)).trans (by
        have := hs.1
        have := hs.2
        gcongr)) (x := 0) (y := t) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
  rw [h0, sub_zero, sub_zero, Real.norm_of_nonneg ht, mul_assoc, ← pow_succ] at h1
  exact h1

variable (m ν) in
/-- The conditional mean of `Y + X²` minus the square of the conditional mean of `X`. -/
def dispersion (X Y : Ω → ℝ) (ω : Ω) : ℝ :=
  cond m ν (fun σ => Y σ + X σ * X σ) ω - cond m ν X ω ^ 2

/-- Second order expansion of the product of the weights at two opposite times. -/
theorem IsRegular.pair_expansion {T : Turn Ω} {E X Y W : Ω → ℝ} {C : ℝ}
    (h : IsRegular T E X Y W C) {s : ℝ} (hs : 0 ≤ s) (h1 : s ≤ 1) (ω : Ω) :
    |ctilt m ν T E (fun _ => 1) s ω * ctilt m ν T E (fun _ => 1) (-s) ω - 1 -
      s ^ 2 * dispersion m ν X Y ω| ≤ 8 * envelope m ν C X 1 ω ^ 2 * s ^ 3 := by
  let Z := fun σ => Y σ + X σ * X σ
  let V := fun σ => W σ + 3 * X σ * Y σ + X σ ^ 3
  let q (F : Ω → ℝ) (t : ℝ) := ctilt m ν T E F t ω
  let Θ := envelope m ν C X 1 ω
  have hΘ : 1 ≤ Θ := h.one_le_envelope 1 ω
  have d0 (t : ℝ) : HasDerivAt (q fun _ => 1) (q X t) t := h.hasDerivAt_zero t
  have d1 (t : ℝ) : HasDerivAt (q X) (q Z t) t := h.hasDerivAt_one t
  have d2 (t : ℝ) : HasDerivAt (q Z) (q V t) t := h.hasDerivAt_two t
  have rev {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (t : ℝ) :
      HasDerivAt (fun t => f (-t)) (-f' (-t)) t := by
    refine ((hf (-t)).comp t (hasDerivAt_neg t)).congr_deriv ?_
    ring
  have z0 : q (fun _ => 1) 0 = 1 := by
    change ctilt m ν T E (fun _ => 1) 0 ω = 1
    rw [ctilt, Turn.tilt_zero]
    simp
  have z1 : q X 0 = cond m ν X ω := Turn.tilt_zero
  have z2 : q Z 0 = cond m ν Z ω := Turn.tilt_zero
  let D := dispersion m ν X Y ω
  have hD : D = q Z 0 - q X 0 ^ 2 := by rw [z1, z2]; rfl
  let f (t : ℝ) := q (fun _ => 1) t * q (fun _ => 1) (-t) - 1 - t ^ 2 * D
  let f1 (t : ℝ) := q X t * q (fun _ => 1) (-t) - q (fun _ => 1) t * q X (-t) - 2 * t * D
  let f2 (t : ℝ) := q Z t * q (fun _ => 1) (-t) - 2 * (q X t * q X (-t)) +
    q (fun _ => 1) t * q Z (-t) - 2 * D
  let f3 (t : ℝ) := q V t * q (fun _ => 1) (-t) - 3 * (q Z t * q X (-t)) +
    3 * (q X t * q Z (-t)) - q (fun _ => 1) t * q V (-t)
  have e0 (t : ℝ) : HasDerivAt f (f1 t) t := by
    refine ((((d0 t).mul (rev d0 t)).sub_const 1).sub ((hasDerivAt_pow 2 t).mul_const D)).congr_deriv ?_
    simp only [f1]
    push_cast
    ring
  have e1 (t : ℝ) : HasDerivAt f1 (f2 t) t := by
    refine ((((d1 t).mul (rev d0 t)).sub ((d0 t).mul (rev d1 t))).sub
      (((hasDerivAt_id t).const_mul 2).mul_const D)).congr_deriv ?_
    simp only [f2]
    ring
  have e2 (t : ℝ) : HasDerivAt f2 (f3 t) t := by
    refine (((((d2 t).mul (rev d0 t)).sub (((d1 t).mul (rev d1 t)).const_mul 2)).add
      ((d0 t).mul (rev d2 t))).sub_const (2 * D)).congr_deriv ?_
    simp only [f3]
    ring
  have b (F : Ω → ℝ) (hF : ∀ σ, |F σ| ≤ (4 * C + 1) * Real.exp (3 * |X σ|)) {t : ℝ}
      (ht : |t| ≤ 1) : |q F t| ≤ Θ := h.abs_ctilt_le hF (by simpa using ht) ω
  have hf3 (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) : |f3 t| ≤ 8 * Θ ^ 2 * t ^ 0 := by
    have ha : |t| ≤ 1 := by rwa [abs_of_nonneg ht]
    have ha' : |-t| ≤ 1 := by rwa [abs_neg]
    have g := h.growth (Ω := Ω)
    have p {F G : Ω → ℝ} (hF : ∀ σ, |F σ| ≤ (4 * C + 1) * Real.exp (3 * |X σ|))
        (hG : ∀ σ, |G σ| ≤ (4 * C + 1) * Real.exp (3 * |X σ|)) : |q F t * q G (-t)| ≤ Θ ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (b F hF ha) (b G hG ha') (abs_nonneg _) (by linarith)
    have p1 := abs_le.mp (p (F := V) (G := fun _ => 1) (fun σ => (g σ).2.2.2) fun σ => (g σ).1)
    have p2 := abs_le.mp (p (F := Z) (G := X) (fun σ => (g σ).2.2.1) fun σ => (g σ).2.1)
    have p3 := abs_le.mp (p (F := X) (G := Z) (fun σ => (g σ).2.1) fun σ => (g σ).2.2.1)
    have p4 := abs_le.mp (p (F := fun _ => 1) (G := V) (fun σ => (g σ).1) fun σ => (g σ).2.2.2)
    rw [pow_zero, mul_one, abs_le]
    simp only [f3]
    constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2]
  have hB : 0 ≤ 8 * Θ ^ 2 := by positivity
  have hf2 := fun t ht ht1 => abs_le_of_deriv (n := 0) (t := t) e2 (by
    simp only [f2, neg_zero, z0, hD]
    ring) hB hf3 ht ht1
  have hf1 := fun t ht ht1 => abs_le_of_deriv (n := 1) (t := t) e1 (by
    simp only [f1, neg_zero, z0]
    ring) hB hf2 ht ht1
  exact abs_le_of_deriv (n := 2) e0 (by simp only [f, neg_zero, z0]; ring) hB hf1 hs h1

variable {ι : Type*} {l : Filter ι} {T : ι → Turn Ω} {E X Y W : ι → Ω → ℝ} {C a : ℝ} {M : ℝ → ℝ}

/-- The conditional dispersion converges to a constant in probability. -/
theorem tendsto_dispersion (hm : m ≤ mΩ) (hT : ∀ i t, Measurable[m, m] ((T i).move t))
    (h : ∀ i, IsRegular (T i) (E i) (X i) (Y i) (W i) C)
    (hM : ∀ i r, 0 ≤ r → ∫ σ, Real.exp (r * |X i σ|) ∂ν ≤ M r)
    (hb : ∀ i, IsBalanced m ν (T i) (E i) fun _ => 1) (ha : 0 ≤ a)
    (hl : ∀ s, Tendsto (fun i => ∫ σ, Real.exp (E i ((T i).move s σ) - E i σ) ∂ν) l
      (𝓝 (Real.exp (-(a * s ^ 2) / 2)))) :
    Tendsto (fun i => ∫ ω, min 1 |dispersion m ν (X i) (Y i) ω + 2 * a| ∂ν) l (𝓝 0) := by
  have hc := controlled hm h hM
  have hpair := hc.tendsto_pair ha (fun i s Ψ => (hb i).invariant hm (hT i) (h i).first s Ψ)
    fun s => (hl s).congr fun i => by
      have h1 := integral_cond hm (ν := ν) (((h i).first.base.comp
        ((T i).continuous_right s)).sub (h i).first.base).rexp
      refine Eq.trans h1.symm ?_
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      change _ = ctilt m ν (T i) (E i) (fun _ => 1) s ω
      simp only [ctilt, Turn.tilt, one_mul]
      rfl
  have hB (i : ι) : Integrable (fun ω => envelope m ν C (X i) 1 ω ^ 2) ν ∧
      ∫ ω, envelope m ν C (X i) 1 ω ^ 2 ∂ν ≤ envelopeMoment C M 1 := by
    have hle (ω : Ω) : envelope m ν C (X i) 1 ω ^ 2 ≤ envelope m ν C (X i) 1 ω ^ 4 :=
      pow_le_pow_right₀ (hc.one_le i 1 ω) (by norm_num)
    have hi := (hc.integrable i 1).mono' ((hc.measurable_bound i 1).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hle ω)
    exact ⟨hi, (integral_mono hi (hc.integrable i 1) hle).trans (hc.fourth i 1)⟩
  set B := envelopeMoment C M 1
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, s ≤ 1 ∧ 2 * a * s ^ 2 ≤ 1 ∧ 8 * B * s + 4 * a ^ 2 * s ^ 2 < ε / 2 := by
    have h1 : Continuous fun s : ℝ => 2 * a * s ^ 2 := by fun_prop
    have h2 : Continuous fun s : ℝ => 8 * B * s + 4 * a ^ 2 * s ^ 2 := by fun_prop
    refine nhdsWithin_le_nhds ?_
    filter_upwards [Iic_mem_nhds (zero_lt_one (α := ℝ)),
      (h1.tendsto 0).eventually (Iic_mem_nhds (show 2 * a * 0 ^ 2 < 1 by simp)),
      (h2.tendsto 0).eventually (Iio_mem_nhds (show 8 * B * 0 + 4 * a ^ 2 * 0 ^ 2 < ε / 2 by
        simpa using hε))] with s h3 h4 h5
    exact ⟨h3, h4, h5⟩
  obtain ⟨s, ⟨hs1, hs2, hs3⟩, hs0⟩ := (hsmall.and self_mem_nhdsWithin).exists
  have hs0' : 0 < s := hs0
  filter_upwards [Metric.tendsto_nhds.mp (hpair s) (s ^ 2 * (ε / 2)) (by positivity)] with i hi
  rw [Real.dist_eq, sub_zero] at hi ⊢
  rw [abs_of_nonneg (integral_nonneg fun ω => le_min zero_le_one (abs_nonneg _))] at hi ⊢
  let G (ω : Ω) := min 1 |weightPath m ν (h i).first ω s * weightPath m ν (h i).first ω (-s) -
    Real.exp (-(2 * a * s ^ 2))|
  have hGm : Measurable G := by
    have h1 := (measurable_ctilt (m := m) (ν := ν) (T := T i) (F := fun _ => 1) continuous_const
      (h i).first.base s).mono hm le_rfl
    have h2 := (measurable_ctilt (m := m) (ν := ν) (T := T i) (F := fun _ => 1) continuous_const
      (h i).first.base (-s)).mono hm le_rfl
    exact measurable_const.min (continuous_abs.measurable.comp ((h1.mul h2).sub_const _))
  have hGi : Integrable G ν := integrable_bounded (c := 1) hGm fun ω => by
    rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
    exact min_le_left _ _
  have hdm : Measurable (dispersion m ν (X i) (Y i)) := by
    have h1 := (measurable_cond (m := m) (ν := ν) ((h i).second.slope.add
      ((h i).first.slope.mul (h i).first.slope))).mono hm le_rfl
    have h2 := (measurable_cond (m := m) (ν := ν) (h i).first.slope).mono hm le_rfl
    exact h1.sub (h2.pow_const 2)
  have hdi : Integrable (fun ω => min 1 |dispersion m ν (X i) (Y i) ω + 2 * a|) ν :=
    integrable_bounded (c := 1) (measurable_const.min (continuous_abs.measurable.comp (hdm.add_const _))) fun ω => by
      rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
      exact min_le_left _ _
  have point (ω : Ω) : s ^ 2 * min 1 |dispersion m ν (X i) (Y i) ω + 2 * a| ≤
      G ω + 8 * s ^ 3 * envelope m ν C (X i) 1 ω ^ 2 + 4 * a ^ 2 * s ^ 4 := by
    have h1 := (h i).pair_expansion (m := m) (ν := ν) hs0'.le hs1 ω
    have h2 := Real.abs_exp_sub_one_sub_id_le (x := -(2 * a * s ^ 2)) (by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact hs2)
    set d := dispersion m ν (X i) (Y i) ω
    set g := weightPath m ν (h i).first ω s * weightPath m ν (h i).first ω (-s)
    change |g - 1 - s ^ 2 * d| ≤ _ at h1
    set e := Real.exp (-(2 * a * s ^ 2))
    have h3 : s ^ 2 * |d + 2 * a| ≤ |g - e| + 8 * s ^ 3 * envelope m ν C (X i) 1 ω ^ 2 +
        4 * a ^ 2 * s ^ 4 := by
      rw [← abs_of_nonneg (sq_nonneg s), ← abs_mul]
      have h4 : s ^ 2 * (d + 2 * a) = (g - e) - (g - 1 - s ^ 2 * d) +
          (e - 1 - -(2 * a * s ^ 2)) := by ring
      rw [h4]
      refine (abs_add_le _ _).trans ?_
      have h5 := abs_sub (g - e) (g - 1 - s ^ 2 * d)
      have h6 : (-(2 * a * s ^ 2)) ^ 2 = 4 * a ^ 2 * s ^ 4 := by ring
      rw [h6] at h2
      linarith
    have h7 : 0 ≤ 8 * s ^ 3 * envelope m ν C (X i) 1 ω ^ 2 := by positivity
    have h8 : 0 ≤ 4 * a ^ 2 * s ^ 4 := by positivity
    change _ ≤ min 1 |g - e| + _ + _
    rcases le_total 1 |g - e| with h9 | h9
    · rw [min_eq_left h9]
      have h10 : s ^ 2 * min 1 |d + 2 * a| ≤ 1 * 1 :=
        mul_le_mul (pow_le_one₀ hs0'.le hs1) (min_le_left _ _)
          (le_min zero_le_one (abs_nonneg _)) zero_le_one
      linarith
    · rw [min_eq_right h9]
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg s)).trans h3
  have hint := integral_mono (hdi.const_mul (s ^ 2))
    ((hGi.add ((hB i).1.const_mul (8 * s ^ 3))).add (integrable_const (4 * a ^ 2 * s ^ 4))) point
  have hsum : ∫ ω, (G ω + 8 * s ^ 3 * envelope m ν C (X i) 1 ω ^ 2 + 4 * a ^ 2 * s ^ 4) ∂ν =
      ∫ ω, G ω ∂ν + 8 * s ^ 3 * ∫ ω, envelope m ν C (X i) 1 ω ^ 2 ∂ν + 4 * a ^ 2 * s ^ 4 := by
    have h1 : Integrable (fun ω => G ω + 8 * s ^ 3 * envelope m ν C (X i) 1 ω ^ 2) ν :=
      hGi.add ((hB i).1.const_mul _)
    rw [integral_add h1 (integrable_const _), integral_add hGi ((hB i).1.const_mul _),
      integral_const_mul]
    simp
  have hint' : s ^ 2 * ∫ ω, min 1 |dispersion m ν (X i) (Y i) ω + 2 * a| ∂ν ≤
      ∫ ω, G ω ∂ν + 8 * s ^ 3 * ∫ ω, envelope m ν C (X i) 1 ω ^ 2 ∂ν + 4 * a ^ 2 * s ^ 4 := by
    rw [← integral_const_mul, ← hsum]
    exact hint
  have hfin : s ^ 2 * ∫ ω, min 1 |dispersion m ν (X i) (Y i) ω + 2 * a| ∂ν < s ^ 2 * ε := by
    refine hint'.trans_lt ?_
    have h1 := mul_le_mul_of_nonneg_left (hB i).2 (show 0 ≤ 8 * s ^ 3 by positivity)
    have h2 := mul_lt_mul_of_pos_left hs3 (show 0 < s ^ 2 by positivity)
    change ∫ ω, G ω ∂ν < _ at hi
    nlinarith
  exact lt_of_mul_lt_mul_left hfin (sq_nonneg s)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
