module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope.Tail
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Slope.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Stationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The quadrant derivatives of a mean over the signs in infinite volume. The
means in the boxes with positive exterior signs are smooth functions of finitely
many sites, and their gradients converge in mean, summed over all sites,
continuity/plane-stiffness.md, (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open Filter MeasureTheory Slope
open Local (pairCovariance star)
open Mark (Axes)
open Color (cover shade quench swirlAt HasGradient continuous_cover)
open QuantumFieldTheory.SpinField.Critical.Replacement (tendsto_box)
open scoped Classical ENNReal Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {H : SpinConfiguration N → ℝ} {D : Site → SpinConfiguration N → ℝ}

/-- Bounded measurable functions that converge everywhere converge in mean. -/
theorem tendsto_mean {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {F : ℕ → A → ℝ} {f : A → ℝ} {K : ℝ} (hF : ∀ n, Measurable (F n)) (hf : Measurable f)
    (hK : ∀ n a, |F n a| ≤ K) (hK' : ∀ a, |f a| ≤ K)
    (h : ∀ a, Tendsto (fun n => F n a) atTop (𝓝 (f a))) :
    Tendsto (fun n => ∫⁻ a, ‖f a - F n a‖ₑ ∂μ) atTop (𝓝 0) := by
  have h1 := tendsto_lintegral_of_dominated_convergence (μ := μ) (F := fun n a => ‖f a - F n a‖ₑ)
    (f := fun _ => 0) (fun _ => ENNReal.ofReal (K + K)) (fun n => (hf.sub (hF n)).eNorm)
    (fun n => .of_forall fun a => ?_) (by simp) (.of_forall fun a => ?_)
  · simpa using h1
  · dsimp only
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add (hK' a) (hK n a)))
  · have h2 := ((tendsto_const_nhds (x := f a)).sub (h a)).eNorm
    simpa using h2

theorem ae_cover (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    ∀ᵐ η ∂(shade E ν).toMeasure, cover E η = η := by
  have hm : MeasurableSet {η | cover E η = η} :=
    (isClosed_eq (continuous_cover E) continuous_id).measurableSet
  exact (ae_map_iff (continuous_cover E).measurable.aemeasurable hm).mpr
    (.of_forall fun σ => cover_cover E σ)

/-- The mean of the covariances is the same for the state and for its environment. -/
theorem lintegral_pairCovariance (hβ : 0 ≤ β) (B : Finset Site) (x : Site) :
    ∫⁻ η, ENNReal.ofReal (∑ y ∈ B, ∑ z ∈ star x, pairCovariance β 0 E η y z)
      ∂(shade E ν).toMeasure = ENNReal.ofReal (tail β E ν B x) := by
  have hi (μ : ProbabilityMeasure (SpinConfiguration N)) (y z : Site) :=
    Local.integrable_pairCovariance hβ 0 E μ y z
  have hc (y z : Site) : ∫ η, pairCovariance β 0 E η y z ∂(shade E ν).toMeasure =
      ∫ σ, pairCovariance β 0 E σ y z ∂ν.toMeasure := by
    rw [integral_shade (Local.measurable_pairCovariance hβ 0 E y z)]
    simp only [pairCovariance, (amplitude_cover E _).1, (amplitude_cover E _).2]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => hi _ y z)
    (.of_forall fun η => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ =>
      Local.pairCovariance_nonneg hβ E η y z),
    integral_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => hi _ y z, tail]
  refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun y _ => ?_)
  rw [integral_finsetSum _ fun z _ => hi _ y z]
  exact Finset.sum_congr rfl fun z _ => hc y z

/-- The mean over the signs of a smooth local function has the slope as its
quadrant gradient. -/
theorem hasSlope (hβ : 0 ≤ β) (hs : SignDecay β E ν) : HasSlope β E ν := by
  intro B H D cH hH cD hB hd
  let μ := (shade E ν).toMeasure
  have hD (x : Site) := dependsOn_deriv hH hB hd x
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn cH.continuousOn
  have hK' (σ : SpinConfiguration N) : |H σ| ≤ K := hK σ trivial
  have hL (x : Site) : ∃ L : ℝ, 0 ≤ L ∧ ∀ σ, |D x σ| ≤ L := by
    obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn (cD x).continuousOn
    exact ⟨max L 0, le_max_right _ _, fun σ => (hL σ trivial).trans (le_max_left _ _)⟩
  choose L hL0 hL using hL
  let c := K * (12 * β)
  obtain ⟨σ₀⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  have hc : 0 ≤ c := mul_nonneg ((abs_nonneg _).trans (hK' σ₀)) (by positivity)
  have hG : quench β 0 E H =ᵐ[μ] boxMean β E H none := by
    filter_upwards [ae_cover E ν] with η hη
    rw [quench_eq_boxMean cH, hη]
  have hS (x : Site) : slope β E H D x =ᵐ[μ] boxSlope β E H D none x := by
    filter_upwards [ae_cover E ν] with η hη
    rw [slope_eq, hη]
  let g (n : ℕ) : ℝ≥0∞ := ∫⁻ η, ‖boxMean β E H none η - boxMean β E H (some (box n)) η‖ₑ ∂μ
  let e (n : ℕ) (x : Site) : ℝ≥0∞ :=
    ∫⁻ η, ‖boxSlope β E H D none x η - boxSlope β E H D (some (box n)) x η‖ₑ ∂μ
  have hg : Tendsto g atTop (𝓝 0) := tendsto_mean (fun n => measurable_boxMean hβ cH hH _)
    (measurable_boxMean hβ cH hH _) (fun n => abs_boxMean_le hK' _) (abs_boxMean_le hK' _)
    fun η => (tendsto_boxMean hβ hH η).comp tendsto_box
  have he (x : Site) : Tendsto (fun n => e n x) atTop (𝓝 0) :=
    tendsto_mean (fun n => measurable_boxSlope hβ cH hH (cD x) (hD x) _)
      (measurable_boxSlope hβ cH hH (cD x) (hD x) _)
      (fun n => abs_boxSlope_le hβ hK' (hL x) _) (abs_boxSlope_le hβ hK' (hL x) _)
      fun η => (tendsto_boxSlope hβ hH (hD x) η).comp tendsto_box
  let b (x : Site) : ℝ := (if x ∈ B then 2 * (L x + 2 * c) else 0) + 2 * c * tail β E ν B x
  have hb : Summable b := (summable_of_ne_finset_zero (s := B) fun x hx => ite_eq_right hx).add
    ((summable_tail hβ hs B).mul_left _)
  have hbound (n : ℕ) (x : Site) : e n x ≤ ENNReal.ofReal (b x) := by
    have ht := tail_nonneg (E := E) (ν := ν) hβ B x
    by_cases hx : x ∈ B
    · refine (lintegral_mono fun η => ?_).trans_eq ((lintegral_const _).trans
        (by rw [measure_univ, mul_one]))
      rw [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
      have h1 (v : Option (Finset Site)) := abs_boxSlope_le (E := E) hβ hK' (hL x) v η
      have h2 : b x = 2 * (L x + 2 * c) + 2 * c * tail β E ν B x := by
        simp only [b, hx, ite_true]
      rw [h2]
      have h3 := mul_nonneg (mul_nonneg zero_le_two hc) ht
      linarith only [h1 none, h1 (some (box n)), h3, show c = K * (12 * β) from rfl]
    · have h1 (v : Option (Finset Site)) (η : SpinConfiguration N) :
          |boxSlope β E H D v x η| ≤ c * ∑ y ∈ B, ∑ z ∈ star x, pairCovariance β 0 E η y z := by
        have h2 : boxSlope β E H D v x η = boxCov β E H v x η := by
          simp only [boxSlope, hB x hx, mul_zero, integral_zero, zero_add]
        rw [h2]
        exact abs_boxCov_le hβ hH hK' v x η
      have h2 : ENNReal.ofReal (b x) = ENNReal.ofReal (2 * c) * ENNReal.ofReal (tail β E ν B x) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        simp only [b, hx, ite_false, zero_add]
      rw [h2, ← lintegral_pairCovariance hβ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun η => ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
      linarith only [h1 none η, h1 (some (box n)) η]
  have hsum : Tendsto (fun n => ∑' x, e n x) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence (μ := Measure.count) (F := e)
      (f := fun _ : Site => 0) (fun x => ENNReal.ofReal (b x)) (fun n => measurable_of_countable _)
      (fun n => .of_forall (hbound n)) (by
        rw [lintegral_count]
        exact hb.tsum_ofReal_ne_top) (.of_forall he)
    simpa only [lintegral_count, tsum_zero] using h
  refine ⟨((measurable_boxMean hβ cH hH none).aestronglyMeasurable).congr hG.symm,
    fun x => ((measurable_boxSlope hβ cH hH (cD x) (hD x) none).aestronglyMeasurable).congr
      (hS x).symm, fun ε hε => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := ((hg.eventually_le_const hε).and (hsum.eventually_le_const hε)).exists
  refine ⟨B ∪ neighborhood (box n), boxMean β E H (some (box n)), boxSlope β E H D (some (box n)),
    isSmooth_box hβ cH hH cD hB hd _, ?_, ?_⟩
  · refine (lintegral_congr_ae ?_).trans_le hn1
    filter_upwards [hG] with η hη
    rw [hη]
  · refine le_trans (le_of_eq (tsum_congr fun x => lintegral_congr_ae ?_)) hn2
    filter_upwards [hS x] with η hη
    rw [hη]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
