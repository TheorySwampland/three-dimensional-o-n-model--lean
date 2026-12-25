module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Cap
import Mathlib.Tactic

/-! The Newton form of windows of class `C ^ 2` is symmetric and nonnegative,
plateau/hit.md, (1), the lower half of the capacity formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase
open Newton (Space laplacian)
open Chain (newton cap)
open scoped Topology

variable {f g η : Space → ℝ} {x : Space}

/-- The energy form of two windows. -/
def pair (f g : Space → ℝ) : ℝ := ∫ x, f x * newton g x

theorem integrable_pair (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g)
    (hgc : HasCompactSupport g) : Integrable fun x => f x * newton g x :=
  (hf.mul (continuous_newton hg hgc)).integrable_of_hasCompactSupport hfc.mul_right

theorem newton_line (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g)
    (hgc : HasCompactSupport g) (t : ℝ) (x : Space) :
    newton (fun x => f x + t * g x) x = newton f x + t * newton g x := by
  simp only [newton]
  rw [← integral_const_mul, ← integral_add (integrable_newton hf hfc x)
    ((integrable_newton hg hgc x).const_mul t)]
  exact integral_congr_ae (ae_of_all _ fun y => by ring)

theorem exists_ball (hc : HasCompactSupport f) : ∃ L : ℝ, 0 < L ∧ ∀ x, L ≤ ‖x‖ → f x = 0 := by
  obtain ⟨L, hL⟩ := hc.isBounded.exists_norm_le
  refine ⟨|L| + 1, by positivity, fun x hx => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  linarith [hL x h, le_abs_self L]

/-- The form is symmetric. -/
theorem pair_comm (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g)
    (hgc : HasCompactSupport g) : pair f g = pair g f := by
  obtain ⟨A, hA, hfA⟩ := exists_ball hfc
  obtain ⟨B, hB, hgB⟩ := exists_ball hgc
  let k (w : Space) : ℝ := (Metric.ball (0 : Space) (A + B)).indicator (fun w => ‖w‖⁻¹) w
  have hk : Integrable k := (integrable_indicator_iff measurableSet_ball).mpr
    (Far.Capacity.integrable_ball_inv (A + B))
  have h1 := (hg.integrable_of_hasCompactSupport (μ := (volume : Measure Space)) hgc).convolution_integrand
    (ContinuousLinearMap.mul ℝ ℝ) hk
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf
  have h2 : Integrable (Function.uncurry fun x y => f x * (g y * ‖x - y‖⁻¹)) (volume.prod volume) := by
    have h3 : Integrable (fun p : Space × Space => f p.1 * (g p.2 * k (p.1 - p.2)))
        (volume.prod volume) :=
      Integrable.bdd_mul (c := C) h1 (hf.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun p => hC p.1)
    refine h3.congr (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry]
    by_cases hp : f p.1 = 0
    · rw [hp, zero_mul, zero_mul]
    by_cases hq : g p.2 = 0
    · rw [hq, zero_mul, zero_mul]
    have h4 : ‖p.1‖ < A := not_le.mp fun h => hp (hfA _ h)
    have h5 : ‖p.2‖ < B := not_le.mp fun h => hq (hgB _ h)
    have h6 : k (p.1 - p.2) = ‖p.1 - p.2‖⁻¹ := indicator_of_mem (mem_ball_zero_iff.mpr
      ((norm_sub_le _ _).trans_lt (by linarith))) _
    rw [h6]
  have h7 := integral_integral_swap h2
  have e1 : pair f g = ∫ x, ∫ y, f x * (g y * ‖x - y‖⁻¹) :=
    integral_congr_ae (ae_of_all _ fun x => (integral_const_mul _ _).symm)
  have e2 : pair g f = ∫ y, ∫ x, f x * (g y * ‖x - y‖⁻¹) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [newton, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by
      dsimp only
      rw [norm_sub_rev y x]
      ring)
  rw [e1, e2, h7]

theorem pair_line (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g)
    (hgc : HasCompactSupport g) (t : ℝ) : pair (fun x => f x + t * g x) (fun x => f x + t * g x) =
      pair f f + 2 * t * pair f g + t ^ 2 * pair g g := by
  have i1 := integrable_pair hf hfc hf hfc
  have i2 := (integrable_pair hf hfc hg hgc).const_mul t
  have i3 := (integrable_pair hg hgc hf hfc).const_mul t
  have i4 := (integrable_pair hg hgc hg hgc).const_mul (t ^ 2)
  have e1 : pair (fun x => f x + t * g x) (fun x => f x + t * g x) =
      ∫ x, (f x * newton f x + t * (f x * newton g x)) + (t * (g x * newton f x) +
        t ^ 2 * (g x * newton g x)) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [newton_line hf hfc hg hgc]
    ring
  rw [e1, integral_add (i1.fun_add i2) (i3.fun_add i4), integral_add i1 i2, integral_add i3 i4,
    integral_const_mul, integral_const_mul, integral_const_mul]
  have h1 := pair_comm hg hgc hf hfc
  simp only [pair] at h1 ⊢
  rw [h1]
  ring

/-- The potential decays like the inverse distance. -/
theorem abs_newton_le (hf : Continuous f) (hc : HasCompactSupport f) {L : ℝ}
    (hL : ∀ x, L ≤ ‖x‖ → f x = 0) (hx : 0 < ‖x‖) (hx2 : 2 * L ≤ ‖x‖) :
    |newton f x| ≤ 2 * (∫ y, |f y|) / ‖x‖ := by
  have hi : Integrable fun y => |f y| := (hf.integrable_of_hasCompactSupport hc).abs
  have h1 : 2 * (∫ y, |f y|) / ‖x‖ = ∫ y, |f y| * (2 / ‖x‖) := by
    rw [integral_mul_const]
    ring
  rw [h1, newton]
  suffices hd : ∀ y, ‖f y * ‖x - y‖⁻¹‖ ≤ |f y| * (2 / ‖x‖) from
    norm_integral_le_of_norm_le (hi.mul_const _) (ae_of_all _ hd)
  intro y
  rw [norm_mul, Real.norm_eq_abs, norm_inv, norm_norm]
  by_cases h0 : L ≤ ‖y‖
  · rw [hL y h0, abs_zero, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h2 : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y, not_le.mp h0]
    refine (inv_anti₀ (by positivity) h2).trans_eq ?_
    rw [inv_div]

/-- The energy of a cut-off potential is the form up to the cost of the cutoff. -/
theorem energy_newton (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (hη : ContDiff ℝ 2 η)
    (hηc : HasCompactSupport η) (h1 : ∀ x, f x ≠ 0 → η x = 1) :
    ∫ x, ‖fderiv ℝ (fun x => η x * newton f x) x‖ ^ 2 =
      4 * Real.pi * pair f f + ∫ x, newton f x ^ 2 * ‖fderiv ℝ η x‖ ^ 2 := by
  have h2 : ∫ x, laplacian (newton f) x * (η x ^ 2 * newton f x) = -(4 * Real.pi * pair f f) := by
    rw [pair, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [laplacian_newton hf hc]
    by_cases h0 : f x = 0
    · rw [h0]; ring
    · rw [h1 x h0]; ring
  rw [energy_cutoff hη hηc (contDiff_newton (n := 2) hf hc), h2]
  ring

theorem compact_cap {r : ℝ} (hr : 0 < r) (c : Space) : HasCompactSupport fun x => cap r (x - c) := by
  refine .of_support_subset_isCompact (isCompact_closedBall c (3 / 2 * r)) fun x hx => ?_
  by_contra h
  rw [mem_closedBall_iff_norm, not_le] at h
  exact hx (Chain.cap_zero hr h.le)

/-- The form is nonnegative. -/
theorem pair_nonneg (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) : 0 ≤ pair f f := by
  obtain ⟨L, hL0, hL⟩ := exists_ball hc
  obtain ⟨C, hC, hcost⟩ := exists_cap_cost
  let A := 2 * ∫ y, |f y|
  have hA : 0 ≤ A := mul_nonneg zero_le_two (integral_nonneg fun y => abs_nonneg _)
  have key (M : ℝ) (hM : 2 * L ≤ M) : -(C * A ^ 2 / M) ≤ 4 * Real.pi * pair f f := by
    have hM0 : 0 < M := by linarith
    have hd : ContDiff ℝ 2 fun x : Space => cap M (x - 0) := Chain.contDiff_shift (Chain.contDiff_cap M) 0
    have h1 := energy_newton hf hc hd (compact_cap hM0 0) fun x hx => Chain.cap_one hM0 (by
      rw [sub_zero]
      linarith [not_le.mp fun h => hx (hL x h)])
    have h2 := hcost (newton f) (A / M) M 0 (continuous_newton hf.continuous hc) hM0
      fun x hx _ => by
        rw [sub_zero] at hx
        refine (abs_newton_le hf.continuous hc hL (by linarith) (by linarith)).trans ?_
        exact div_le_div_of_nonneg_left hA hM0 hx
    have h3 : 0 ≤ ∫ x, ‖fderiv ℝ (fun x => cap M (x - 0) * newton f x) x‖ ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    have h4 : C * (A / M) ^ 2 * M = C * A ^ 2 / M := by field_simp
    rw [h4] at h2
    linarith
  have h5 : Filter.Tendsto (fun M : ℝ => -(C * A ^ 2 / M)) Filter.atTop (𝓝 (-0)) :=
    (tendsto_const_nhds.div_atTop Filter.tendsto_id).neg
  have h6 : (-0:ℝ) ≤ 4 * Real.pi * pair f f :=
    le_of_tendsto h5 ((Filter.eventually_ge_atTop (2 * L)).mono key)
  have hp := Real.pi_pos
  rw [neg_zero] at h6
  exact nonneg_of_mul_nonneg_right h6 (by positivity)

/-- Cauchy's inequality in the arithmetic form. -/
theorem pair_le (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) : pair f g ≤ (pair f f + pair g g) / 2 := by
  have h1 : ContDiff ℝ 2 fun x => f x + (-1) * g x := hf.add (contDiff_const.mul hg)
  have h2 := pair_nonneg h1 (hfc.add hgc.mul_left)
  rw [pair_line hf.continuous hfc hg.continuous hgc] at h2
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
