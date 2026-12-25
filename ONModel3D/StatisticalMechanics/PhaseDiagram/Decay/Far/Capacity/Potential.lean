module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity.Near
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Wave
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Calm
import Mathlib.Tactic

/-! The lattice potential of a sampled window converges to its Newton potential, uniformly on
compact sets, also on the support of the window, steep/capacity.md, support and harmonicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (point point_sub card_box_le family_sum)
open Chain (sample potential sample_sum)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {f : Space → ℝ} {K a : ℝ} {L : ℕ}

/-- The Newton potential with the kernel cut off near the pole. -/
def smear (f : Space → ℝ) (a : ℝ) (y : Space) : ℝ := ∫ x, f x * (max a ‖x - y‖)⁻¹

theorem max_pos (ha : 0 < a) (t : ℝ) : 0 < max a t := lt_max_of_lt_left ha

theorem continuous_cut (hf : Continuous f) (ha : 0 < a) :
    Continuous fun p : Space × Space => f p.2 * (max a ‖p.2 - p.1‖)⁻¹ :=
  (hf.comp continuous_snd).mul ((continuous_const.max
    (continuous_snd.sub continuous_fst).norm).inv₀ fun _ => (max_pos ha _).ne')

theorem continuous_smear (hf : Continuous f) (hs : ∀ x, (L:ℝ) ≤ ‖x‖ → f x = 0) (ha : 0 < a) :
    Continuous (smear f a) := by
  have h1 := continuous_parametric_integral_of_continuous (μ := (volume : Measure Space))
    (f := fun y x => f x * (max a ‖x - y‖)⁻¹) (continuous_cut hf ha)
    (isCompact_closedBall (0 : Space) L)
  refine h1.congr fun y => setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  rw [hs x hx.le, zero_mul]

/-- The cut changes the potential by at most a multiple of the square of the radius. -/
theorem abs_smear_sub_le (hf : Continuous f) (hs : ∀ x, (L:ℝ) ≤ ‖x‖ → f x = 0) (hK : ∀ x, |f x| ≤ K)
    (ha : 0 < a) (y : Space) :
    |(∫ x, f x * ‖x - y‖⁻¹) - smear f a y| ≤ K * (2 * Real.pi * a ^ 2) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  let J (x : Space) : ℝ := (Metric.ball (0 : Space) a).indicator (fun x => ‖x‖⁻¹) (x - y)
  have hJ : Integrable J :=
    ((integrable_indicator_iff measurableSet_ball).mpr (integrable_ball_inv a)).comp_sub_right y
  have hJ2 : ∫ x, J x = 2 * Real.pi * a ^ 2 := by
    rw [← integral_ball_inv ha, ← integral_indicator measurableSet_ball]
    exact integral_sub_right_eq_self (fun x => (Metric.ball (0 : Space) a).indicator (fun x => ‖x‖⁻¹) x) y
  let G (x : Space) : ℝ := f x * (max a ‖x - y‖)⁻¹
  have hG : Integrable G := by
    refine Continuous.integrable_of_hasCompactSupport
      ((continuous_cut hf ha).comp (continuous_const.prodMk continuous_id)) ?_
    refine .of_support_subset_isCompact (isCompact_closedBall (0 : Space) L) fun x hx => ?_
    by_contra h1
    rw [mem_closedBall_zero_iff, not_le] at h1
    exact hx (by simp only [G, hs x h1.le, zero_mul])
  let d (x : Space) : ℝ := f x * ‖x - y‖⁻¹ - G x
  have hne : ∀ᵐ x : Space, x ≠ y := compl_mem_ae_iff.mpr (measure_singleton y)
  have hd : ∀ᵐ x : Space, ‖d x‖ ≤ K * J x := by
    filter_upwards [hne] with x hx
    have h1 : d x = f x * (‖x - y‖⁻¹ - (max a ‖x - y‖)⁻¹) := by simp only [d, G]; ring
    rw [h1, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul (hK x) ?_ (abs_nonneg _) hK0
    by_cases h2 : ‖x - y‖ < a
    · have h3 : J x = ‖x - y‖⁻¹ := indicator_of_mem (mem_ball_zero_iff.mpr h2) _
      have h0 : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      have h4 := inv_anti₀ h0 h2.le
      rw [h3, max_eq_left h2.le, abs_of_nonneg (by linarith)]
      linarith [inv_pos.mpr ha]
    · rw [max_eq_right (not_lt.mp h2), sub_self, abs_zero]
      exact indicator_nonneg (fun x _ => inv_nonneg.mpr (norm_nonneg x)) _
  have hdm : AEStronglyMeasurable d := by
    have h1 : Measurable fun x : Space => f x * ‖x - y‖⁻¹ :=
      hf.measurable.mul (measurable_id.sub_const y).norm.inv
    exact h1.aestronglyMeasurable.sub hG.aestronglyMeasurable
  have hdi : Integrable d := (hJ.const_mul K).mono' hdm hd
  have h1 : ∫ x, f x * ‖x - y‖⁻¹ = smear f a y + ∫ x, d x := by
    rw [smear, ← integral_add hG hdi]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [d, G]; ring)
  rw [h1, add_sub_cancel_left, ← hJ2, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hJ.const_mul K) hd

/-- The lattice potential of a window converges to its Newton potential. -/
theorem potential_limit (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hf : Continuous f) (hL : 1 ≤ L) (hs : ∀ x, (L:ℝ) ≤ ‖x‖ → f x = 0)
    {Y : Set Space} (hY : IsCompact Y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ z : Site, point R z ∈ Y →
      |potential i j ν (sample R L f) z - axial i j ν R * ∫ x, f x * ‖x - point R z‖⁻¹| ≤
        ε * axial i j ν R := by
  classical
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 < K ∧ ∀ x, |f x| ≤ K := by
    obtain ⟨K, hK⟩ := (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Space) L) fun x hx => mem_closedBall_zero_iff.mpr
        (not_lt.mp fun h => hx (hs x h.le))).exists_bound_of_continuous hf
    exact ⟨|K| + 1, by positivity, fun x => (hK x).trans (by linarith [le_abs_self K])⟩
  obtain ⟨C, hC, hnear⟩ := near_sum hN h hij hq
  obtain ⟨M, hM⟩ := hY.isBounded.exists_norm_le
  have hp := Real.pi_pos
  let a : ℝ := min 1 (ε / (4 * (K * (C + 2 * Real.pi))))
  have ha : 0 < a := lt_min one_pos (by positivity)
  have ha2 : K * (C + 2 * Real.pi) * a ^ 2 ≤ ε / 4 := by
    have h1 : a ^ 2 ≤ a := by nlinarith [min_le_left 1 (ε / (4 * (K * (C + 2 * Real.pi))))]
    have h2 : a ≤ ε / (4 * (K * (C + 2 * Real.pi))) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ K * (C + 2 * Real.pi))]
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  let δ : ℝ := ε / (4 * (K * (27 * L ^ 3)))
  have hδ : 0 < δ := by positivity
  have hnewton := Frame.newtonian hN h hij hq
  have hsum := family_sum (F := fun y x => f x * (max a ‖x - y‖)⁻¹) (M := K * a⁻¹) (L := L)
    (continuous_cut hf ha) (fun y x => by
      rw [abs_mul, abs_of_pos (inv_pos.mpr (max_pos ha _))]
      exact mul_le_mul (hK x) (inv_anti₀ ha (le_max_left _ _)) (inv_pos.mpr (max_pos ha _)).le hK0.le)
    (fun y x hx => by rw [hs x hx, zero_mul]) hY (continuous_smear hf hs ha) (fun y _ => rfl)
    (ε := ε / 4) (by positivity)
  filter_upwards [hnear a ha, hnewton a (M + L) δ ha hδ, hsum, eventually_ge_atTop 1]
    with R h1 h2 h3 hR z hz
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have hr3 : (0:ℝ) < (R:ℝ) ^ 3 := by positivity
  have hg := (Growth.profile h hij).pos R
  have hc (v : Site) := (Growth.profile h hij).charge_nonneg v
  set g := axial i j ν R
  set B := box (L * R)
  let k (x : Site) : ℝ := (max a ‖point R x - point R z‖)⁻¹
  have hdist (x : Site) : ‖point R x - point R z‖ = ‖point R (z - x)‖ := by
    rw [point_sub, norm_sub_rev]
  let near (x : Site) : ℝ := if ‖point R (z - x)‖ < a then charge i j 1 ν (z - x) + g * a⁻¹ else 0
  have hterm (x : Site) : |f (point R x) * (charge i j 1 ν (z - x) - g * k x)| ≤
      K * near x + K * (δ * g) := by
    by_cases h0 : f (point R x) = 0
    · rw [h0, zero_mul, abs_zero]
      simp only [near]
      split_ifs
      · have := hc (z - x)
        positivity
      · positivity
    rw [abs_mul, ← mul_add]
    refine mul_le_mul (hK _) ?_ (abs_nonneg _) hK0.le
    simp only [near, k, hdist]
    split_ifs with h4
    · rw [max_eq_left h4.le]
      have h5 := hc (z - x)
      have h6 : 0 ≤ g * a⁻¹ := by positivity
      have h7 : 0 ≤ δ * g := by positivity
      rw [abs_le]
      constructor <;> linarith
    · have h5 := not_lt.mp h4
      have h6 : ‖point R (z - x)‖ ≤ M + L := by
        rw [point_sub]
        exact (norm_sub_le _ _).trans (add_le_add (hM _ hz) (not_lt.mp fun h => h0 (hs _ h.le)))
      have h7 := h2 (z - x) h5 h6
      rw [max_eq_right h5, zero_add]
      have h8 : charge i j 1 ν (z - x) - g * ‖point R (z - x)‖⁻¹ =
          g * (charge i j 1 ν (z - x) / g - ‖point R (z - x)‖⁻¹) := by
        rw [mul_sub, mul_div_cancel₀ _ hg.ne']
      rw [h8, abs_mul, abs_of_pos hg, mul_comm δ]
      exact mul_le_mul_of_nonneg_left h7 hg.le
  have hS1 : |∑ x ∈ B, f (point R x) * (charge i j 1 ν (z - x) - g * k x)| ≤
      K * (C * a ^ 2 * (R ^ 3 * g)) + ε / 4 * (R ^ 3 * g) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => hterm x).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hK0.le) ?_
    · rw [← Finset.sum_filter]
      exact h1 B z
    · calc (B.card : ℝ) * (K * (δ * g)) ≤ 27 * L ^ 3 * R ^ 3 * (K * (δ * g)) := by
            gcongr
            exact card_box_le hL hR
        _ = _ := by
          simp only [δ]
          field_simp
  have hS2 := h3 (point R z) hz
  have hS3 := abs_smear_sub_le (K := K) hf hs hK ha (point R z)
  have e1 : potential i j ν (sample R L f) z =
      (∑ x ∈ B, f (point R x) * charge i j 1 ν (z - x)) / R ^ 3 := by
    rw [potential, sample_sum _ fun x => by rw [zero_mul], Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∑ x ∈ B, f (point R x) * (charge i j 1 ν (z - x) - g * k x) =
      ∑ x ∈ B, f (point R x) * charge i j 1 ν (z - x) - g * ∑ x ∈ B, f (point R x) * k x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e2] at hS1
  set S := ∑ x ∈ B, f (point R x) * charge i j 1 ν (z - x)
  set T := ∑ x ∈ B, f (point R x) * k x
  set I := ∫ x, f x * ‖x - point R z‖⁻¹
  set I' := smear f a (point R z)
  have e3 : S / R ^ 3 - g * I = ((S - g * T) + g * (T - R ^ 3 * I')) / R ^ 3 - g * (I - I') := by
    field_simp
    ring
  rw [e1, e3]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos hr3, abs_mul g, abs_of_pos hg]
  have h5 : |S - g * T + g * (T - R ^ 3 * I')| / R ^ 3 ≤ K * (C * a ^ 2) * g + ε / 2 * g := by
    rw [div_le_iff₀ hr3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul g, abs_of_pos hg]
    have h6 := mul_le_mul_of_nonneg_left hS2 hg.le
    linarith
  have h6 := mul_le_mul_of_nonneg_left hS3 hg.le
  have h7 := mul_le_mul_of_nonneg_right ha2 hg.le
  have h8 := mul_pos hε hg
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity
end
