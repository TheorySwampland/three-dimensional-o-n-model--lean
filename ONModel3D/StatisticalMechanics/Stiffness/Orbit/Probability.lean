module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Estimate

/-! Convergence to a constant in probability, measured by the mean of the truncated
distance. It is stable under linear operations and uniform approximation. With
bounded higher moments it gives convergence of the means and in every finite
order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {l : Filter ι}
  {Z V : ι → Ω → ℝ} {c d : ℝ}


/-- Convergence to a constant in probability. -/
def InProb (ν : Measure Ω) (l : Filter ι) (Z : ι → Ω → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun i => ∫ ω, min 1 |Z i ω - c| ∂ν) l (𝓝 0)

omit [IsProbabilityMeasure ν] in
theorem integral_min_nonneg (F : Ω → ℝ) : 0 ≤ ∫ ω, min 1 |F ω| ∂ν :=
  integral_nonneg fun _ => le_min zero_le_one (abs_nonneg _)

theorem integrable_min {F : Ω → ℝ} (hF : Measurable F) : Integrable (fun ω => min 1 |F ω|) ν :=
  (integrable_const 1).mono' (measurable_const.min (continuous_abs.measurable.comp hF)).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (le_min zero_le_one (abs_nonneg _))]
      exact min_le_left _ _)

theorem integral_min_add_le {F G : Ω → ℝ} (hF : Measurable F) (hG : Measurable G) :
    ∫ ω, min 1 |F ω + G ω| ∂ν ≤ ∫ ω, min 1 |F ω| ∂ν + ∫ ω, min 1 |G ω| ∂ν := by
  rw [← integral_add (integrable_min hF) (integrable_min hG)]
  refine integral_mono (integrable_min (hF.add hG)) ((integrable_min hF).add (integrable_min hG))
    fun ω => ?_
  exact (min_le_min_left 1 (abs_add_le _ _)).trans (min_one_add_le (abs_nonneg _) (abs_nonneg _))

omit [IsProbabilityMeasure ν] in
theorem inProb_of_le {f : ι → ℝ} (h : ∀ᶠ i in l, ∫ ω, min 1 |Z i ω - c| ∂ν ≤ f i)
    (hf : Tendsto f l (𝓝 0)) : InProb ν l Z c :=
  squeeze_zero' (Eventually.of_forall fun _ => integral_min_nonneg _) h hf

theorem InProb.add (hZ : InProb ν l Z c) (hV : InProb ν l V d) (hZm : ∀ i, Measurable (Z i))
    (hVm : ∀ i, Measurable (V i)) : InProb ν l (fun i ω => Z i ω + V i ω) (c + d) := by
  refine inProb_of_le (f := fun i => ∫ ω, min 1 |Z i ω - c| ∂ν + ∫ ω, min 1 |V i ω - d| ∂ν)
    (Eventually.of_forall fun i => ?_) (by simpa using Tendsto.add hZ hV)
  refine le_trans (le_of_eq ?_) (integral_min_add_le ((hZm i).sub_const c) ((hVm i).sub_const d))
  simp only [add_sub_add_comm]

theorem InProb.const_mul (hZ : InProb ν l Z c) (hZm : ∀ i, Measurable (Z i)) (a : ℝ) :
    InProb ν l (fun i ω => a * Z i ω) (a * c) := by
  refine inProb_of_le (f := fun i => (1 + |a|) * ∫ ω, min 1 |Z i ω - c| ∂ν)
    (Eventually.of_forall fun i => ?_) (by simpa using Tendsto.const_mul (1 + |a|) hZ)
  rw [← integral_const_mul]
  refine integral_mono (integrable_min (((hZm i).const_mul a).sub_const _))
    ((integrable_min ((hZm i).sub_const c)).const_mul _) fun ω => ?_
  simp only [← mul_sub, abs_mul]
  have ha := abs_nonneg a
  have hx := abs_nonneg (Z i ω - c)
  rcases le_total 1 |Z i ω - c| with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by linarith)

/-- The mean of the limit is the limit of the means. -/
theorem InProb.tendsto_integral (hZ : InProb ν l Z c) (hZm : ∀ i, Measurable (Z i)) {B : ℝ}
    (hi : ∀ i, Integrable (fun ω => (Z i ω - c) ^ 2) ν) (hB : ∀ᶠ i in l, ∫ ω, (Z i ω - c) ^ 2 ∂ν ≤ B) :
    Tendsto (fun i => ∫ ω, |Z i ω - c| ∂ν) l (𝓝 0) := by
  have point (x : ℝ) {R : ℝ} (hR : 1 ≤ R) : |x| ≤ R * min 1 |x| + x ^ 2 / R := by
    have h0 : 0 ≤ x ^ 2 / R := by positivity
    have hx := abs_nonneg x
    rcases le_total |x| 1 with h | h
    · rw [min_eq_right h]
      nlinarith
    · rw [min_eq_left h, mul_one]
      rcases le_total |x| R with h' | h'
      · linarith
      · have : |x| ≤ x ^ 2 / R := by
          rw [le_div_iff₀ (by linarith), ← sq_abs, sq]
          gcongr
        linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R := 1 + 2 * |B| / ε
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hR0 : 0 < R := by linarith
  have hBR : |B| / R < ε / 2 := by
    rw [div_lt_iff₀ hR0]
    simp only [R]
    field_simp
    linarith
  filter_upwards [Metric.tendsto_nhds.mp hZ (ε / (2 * R)) (by positivity), hB] with i h hBi
  rw [Real.dist_eq, sub_zero] at h ⊢
  rw [abs_of_nonneg (integral_min_nonneg _)] at h
  rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hm := integrable_min (ν := ν) ((hZm i).sub_const c)
  have hint : Integrable (fun ω => |Z i ω - c|) ν := ((hm.const_mul R).add ((hi i).div_const R)).mono'
    (continuous_abs.measurable.comp ((hZm i).sub_const c)).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_abs]; exact point _ hR)
  have h1 := integral_mono hint ((hm.const_mul R).add ((hi i).div_const R)) fun ω => point _ hR
  rw [integral_add' (hm.const_mul R) ((hi i).div_const R), integral_const_mul, integral_div] at h1
  have h2 : (∫ ω, (Z i ω - c) ^ 2 ∂ν) / R ≤ |B| / R := by
    gcongr
    exact hBi.trans (le_abs_self B)
  have h3 : R * ∫ ω, min 1 |Z i ω - c| ∂ν < ε / 2 := by
    calc _ < R * (ε / (2 * R)) := by gcongr
      _ = ε / 2 := by field_simp
  linarith

theorem InProb.tendsto_mean (hZ : InProb ν l Z c) (hZm : ∀ i, Measurable (Z i)) {B : ℝ}
    (hi : ∀ i, Integrable (fun ω => (Z i ω - c) ^ 2) ν) (hB : ∀ᶠ i in l, ∫ ω, (Z i ω - c) ^ 2 ∂ν ≤ B) :
    Tendsto (fun i => ∫ ω, Z i ω ∂ν) l (𝓝 c) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_)
    (hZ.tendsto_integral hZm hi hB))
  have hint : Integrable (fun ω => Z i ω - c) ν := by
    refine ((integrable_const 1).add (hi i)).mono' ((hZm i).sub_const c).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    change |Z i ω - c| ≤ 1 + (Z i ω - c) ^ 2
    nlinarith [sq_abs (Z i ω - c), sq_nonneg (|Z i ω - c| - 1)]
  have h1 : Integrable (Z i) ν :=
    (hint.add (integrable_const c)).congr (ae_of_all _ fun ω => sub_add_cancel _ _)
  have h2 : ∫ ω, (Z i ω - c) ∂ν = (∫ ω, Z i ω ∂ν) - c := by
    rw [integral_sub h1 (integrable_const c)]
    simp
  rw [Real.dist_eq, ← h2]
  exact abs_integral_le_integral_abs

/-- Convergence in every finite order from bounded moments of twice this order. -/
theorem InProb.tendsto_pow (hZ : InProb ν l Z c) (hZm : ∀ i, Measurable (Z i)) {p : ℕ} (hp : p ≠ 0)
    {B : ℝ} (hi : ∀ i, Integrable (fun ω => (|Z i ω - c| ^ p) ^ 2) ν)
    (hB : ∀ᶠ i in l, ∫ ω, (|Z i ω - c| ^ p) ^ 2 ∂ν ≤ B) :
    Tendsto (fun i => ∫ ω, |Z i ω - c| ^ p ∂ν) l (𝓝 0) := by
  have hm (i : ι) : Measurable fun ω => |Z i ω - c| ^ p :=
    (continuous_abs.measurable.comp ((hZm i).sub_const c)).pow_const p
  have h1 : InProb ν l (fun i ω => |Z i ω - c| ^ p) 0 := by
    refine inProb_of_le (Eventually.of_forall fun i => ?_) hZ
    refine integral_mono (integrable_min ((hm i).sub_const 0)) (integrable_min ((hZm i).sub_const c))
      fun ω => ?_
    simp only [sub_zero, abs_pow, abs_abs]
    rcases le_total 1 |Z i ω - c| with h | h
    · rw [min_eq_left h]
      exact min_le_left _ _
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (pow_le_of_le_one (abs_nonneg _) h hp)
  have h2 := h1.tendsto_integral hm (B := B) (fun i => by simpa using hi i) (by simpa using hB)
  refine h2.congr fun i => integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp

/-- Uniform approximation by convergent families. The limit is a constant, and
it is the limit of the means. -/
theorem inProb_of_approx [NeBot l] (hZm : ∀ i, Measurable (Z i)) {B : ℝ}
    (hi : ∀ i (c : ℝ), Integrable (fun ω => (Z i ω - c) ^ 2) ν)
    (hB : ∀ᶠ i in l, ∫ ω, Z i ω ^ 2 ∂ν ≤ B) (hc : Tendsto (fun i => ∫ ω, Z i ω ∂ν) l (𝓝 c))
    (h : ∀ ε : ℝ, 0 < ε → ∃ (V : ι → Ω → ℝ) (d : ℝ), (∀ i, Measurable (V i)) ∧ InProb ν l V d ∧
      ∀ᶠ i in l, ∫ ω, min 1 |Z i ω - V i ω| ∂ν ≤ ε) : InProb ν l Z c := by
  have step (n : ℕ) : ∃ d : ℝ, ∀ᶠ i in l, ∫ ω, min 1 |Z i ω - d| ∂ν ≤ 2 / ((n:ℝ) + 1) := by
    obtain ⟨V, d, hVm, hV, hle⟩ := h (1 / ((n:ℝ) + 1)) (by positivity)
    refine ⟨d, ?_⟩
    filter_upwards [hle, hV.eventually (eventually_le_nhds (show (0:ℝ) < 1 / ((n:ℝ) + 1) by positivity))]
      with i h1 h2
    have h3 := integral_min_add_le (ν := ν) ((hZm i).sub (hVm i)) ((hVm i).sub_const d)
    simp only [Pi.sub_apply, sub_add_sub_cancel] at h3
    refine h3.trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    ring
  choose d hd using step
  have hclose (n k : ℕ) : min 1 |d n - d k| ≤ 2 / ((n:ℝ) + 1) + 2 / ((k:ℝ) + 1) := by
    obtain ⟨i, h1, h2⟩ := ((hd n).and (hd k)).exists
    have h3 := integral_min_add_le (ν := ν) ((hZm i).sub_const (d k)) ((hZm i).sub_const (d n)).neg
    have h4 : ∫ ω, min 1 |Z i ω - d k + (-(fun ω => Z i ω - d n)) ω| ∂ν = min 1 |d n - d k| := by
      simp only [Pi.neg_apply, neg_sub, sub_add_sub_cancel', integral_const, probReal_univ, one_smul]
    rw [h4] at h3
    simp only [Pi.neg_apply, abs_neg] at h3
    linarith
  have hlim0 : Tendsto (fun n : ℕ => 2 / ((n:ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have hcauchy : CauchySeq d := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := (hlim0.eventually (gt_mem_nhds (show (0:ℝ) < min 1 ε / 2 by positivity))).exists
    refine ⟨n, fun k hk => ?_⟩
    have h1 := hclose k n
    have h2 : 2 / ((k:ℝ) + 1) ≤ 2 / ((n:ℝ) + 1) := by gcongr
    have h3 : min 1 |d k - d n| < min 1 ε := by linarith
    rw [Real.dist_eq]
    by_contra h4
    exact h3.not_ge (min_le_min_left 1 (not_lt.mp h4))
  obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hZe : InProb ν l Z e := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n, h1, h2⟩ := ((hlim0.eventually (gt_mem_nhds (show (0:ℝ) < ε / 2 by positivity))).and
      (Metric.tendsto_nhds.mp he (ε / 2) (by positivity))).exists
    filter_upwards [hd n] with i h3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_min_nonneg _)]
    have h4 := integral_min_add_le (ν := ν) ((hZm i).sub_const (d n)) (measurable_const (a := d n - e))
    simp only [sub_add_sub_cancel, integral_const, probReal_univ, one_smul] at h4
    rw [Real.dist_eq] at h2
    have h5 := min_le_right 1 |d n - e|
    linarith
  have hBe : ∀ᶠ i in l, ∫ ω, (Z i ω - e) ^ 2 ∂ν ≤ 2 * B + 2 * e ^ 2 := by
    filter_upwards [hB] with i hBi
    have h0 : Integrable (fun ω => Z i ω ^ 2) ν := by simpa using hi i 0
    refine (integral_mono (hi i e) ((h0.const_mul 2).add (integrable_const (2 * e ^ 2)))
      fun ω => ?_).trans ?_
    · change (Z i ω - e) ^ 2 ≤ 2 * Z i ω ^ 2 + 2 * e ^ 2
      nlinarith [sq_nonneg (Z i ω + e)]
    · rw [integral_add' (h0.const_mul 2) (integrable_const _), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      linarith
  rwa [tendsto_nhds_unique hc (hZe.tendsto_mean hZm (fun i => hi i e) hBe)]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
