module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Average.Mirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Average.Scale

/-! The limit kernel of summable/laplacian.md is homogeneous and has a universal
positive value on the axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {D : Site → ℝ} {P : ℕ → ℕ → ℝ} {U : Ultrafilter ℕ} {E : ℕ → ℝ}

theorem blow_continuous (h : Decaying D) (hP : Slow (energy D) P) (hU : (U : Filter ℕ) ≤ atTop) :
    ContinuousOn (blow D P U) {0}ᶜ := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨a,ha,hk⟩ := exists_coord (x := x) hx
  obtain ⟨C,hC,hc⟩ := blow_close h hP hU ha
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (a/4) (ε/(C+1)), by positivity, fun {y} hy => ?_⟩
  have h1 := hc (dist y x) x y dist_nonneg (hy.le.trans (min_le_left _ _)) hk fun k => by
    rw [← Real.dist_eq, dist_comm]; exact dist_le_pi_dist y x k
  rw [Real.dist_eq]
  have h2 := hy.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h2
  nlinarith [dist_nonneg (x := y) (y := x)]

/-- summable/laplacian.md, the limit kernel of a divergent energy. -/
theorem homogeneous_blow (h : Decaying D) (hP : Slow (energy D) P) (hU : (U : Filter ℕ) ≤ atTop)
    (hr : Reflective 1 D) : Homogeneous (blow D P U) where
  continuous := blow_continuous h hP hU
  scale _ ha _ hx := blow_scale h hP hU ha hx
  flip := blow_flip h hP hU hr
  perm := blow_perm hr
  axis := blow_axis h hP hU hr
  diagonal := blow_diagonal h hP hU hr

theorem Slow.advance (h : Slow E P) (hE : Regular E) (j : ℕ) :
    Tendsto (fun n => ratio E (P n) fun i => E (i+j)) atTop (𝓝 1) := by
  obtain ⟨B,-,hB⟩ := hE.abs_bound
  obtain ⟨K,hK,hs⟩ := hE.step
  have hb j i : |E (i+j)| ≤ K^j * E (i-0) := by
    rw [abs_of_pos (hE.pos _), Nat.sub_zero]
    induction j with
    | zero => simp
    | succ j ih =>
      calc E (i+j+1) ≤ K * E (i+j) := hs _
        _ ≤ K * (K^j * E i) := by gcongr
        _ = _ := by ring
  induction j with
  | zero => exact h.delay hE 0
  | succ j ih =>
    have := (h.shift hE (hb j)).add ih
    rw [zero_add] at this
    refine this.congr fun n => ?_
    rw [h.ratio_sub n (fun i => hB _) (fun i => hB _), sub_add_cancel]
    congr 1
    funext i
    congr 1
    omega

theorem ray_axis {t : ℝ} (ht : 0 < t) : ray ![1,0,0] t = axis ⌊t⌋₊ := by
  funext k
  fin_cases k
  · simp [ray, axis, Int.natCast_floor_eq_floor ht.le]
  · simp [ray, axis]
  · simp [ray, axis]

theorem Decaying.layer_lower (h : Decaying D) : ∃ C, ∀ i,
    (32^4)⁻¹ * energy D (i+4) - C * ((4:ℝ)^i)⁻¹ ≤ layer D (ray ![1,0,0]) i := by
  obtain ⟨M,hM⟩ := h.layer_bounded (x := ![1,0,0]) (fun h0 => by simpa using congrFun h0 0)
    (near_ray _)
  have hM0 := (abs_nonneg _).trans (hM 0)
  refine ⟨4*M+4, fun i => ?_⟩
  rcases lt_or_ge i 2 with hi | hi
  · rw [energy_small (by omega)]
    have h1 : (4:ℝ)⁻¹ ≤ (4^i)⁻¹ := by
      apply inv_anti₀ (by positivity)
      calc (4:ℝ)^i ≤ 4^1 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 := by norm_num
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*M+4 by linarith)
    have := neg_abs_le (layer D (ray ![1,0,0]) i)
    have := hM i
    norm_num at *
    linarith
  · have h8 := eight_le_pow (show 6 ≤ i+4 by omega)
    rw [energy_large (by omega), show i+4-3 = i+1 by omega]
    rw [show i+4-3 = i+1 by omega] at h8
    have h2 : (0:ℝ) < 2^i := by positivity
    have hD := h.nonneg (2^(i+1)) (by omega)
    have h3 : 32^i * D (axis (2^(i+1))) ≤ layer D (ray ![1,0,0]) i := by
      have h4 := intervalIntegral.integral_mono_on (a := (2:ℝ)^i) (b := 2^(i+1))
        (f := fun _ => (2^i)^4 * D (axis (2^(i+1))))
        (pow_le_pow_right₀ (by norm_num) (by omega)) intervalIntegrable_const
        (h.integrable (near_ray ![1,0,0]).measurable _ _) fun t ht => ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul, pow_succ,
          show (2:ℝ)^i * 2 - 2^i = 2^i by ring] at h4
        refine le_trans (le_of_eq ?_) h4
        rw [show (32:ℝ)^i = (2^i)^5 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]; ring
      · have ht0 := h2.trans_le ht.1
        rw [ray_axis ht0]
        have h5 : 2^i ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht.1)
        have h6 : ⌊t⌋₊ ≤ 2^(i+1) := Nat.floor_le_of_le (by exact_mod_cast ht.2)
        have h7 : 2^2 ≤ 2^i := Nat.pow_le_pow_right (by norm_num) hi
        exact mul_le_mul (pow_le_pow_left₀ h2.le ht.1 4) (h.axial _ _ (by omega) h6) hD
          (by positivity)
    have h4 : (0:ℝ) < (4^i)⁻¹ := by positivity
    have h5 : (((4:ℝ)^(i+4))⁻¹) = (4^4)⁻¹ * (4^i)⁻¹ := by rw [pow_add, mul_inv]; ring
    have h6 : (32:ℝ)^(i+4) = 32^4 * 32^i := by rw [pow_add]; ring
    rw [h5, h6, mul_add, mul_assoc ((32:ℝ)^4), inv_mul_cancel_left₀ (by positivity)]
    nlinarith

/-- The axial value of the limit kernel is bounded below by a universal constant. -/
theorem blow_axis_lower (h : Decaying D) (hP : Slow (energy D) P)
    (hU : (U : Filter ℕ) ≤ atTop) : (32^4 : ℝ)⁻¹ ≤ blow D P U ![1,0,0] := by
  have hx : (![1,0,0] : Point 2) ≠ 0 := fun h0 => by simpa using congrFun h0 0
  obtain ⟨M,hM⟩ := h.layer_bounded hx (near_ray _)
  obtain ⟨C,hC⟩ := h.layer_lower
  obtain ⟨B,-,hB⟩ := h.regular.abs_bound
  have h1 := (((hP.advance h.regular 4).const_mul ((32:ℝ)^4)⁻¹).sub
    (hP.ratio_first.const_mul C)).mono_left hU
  rw [mul_zero, sub_zero, mul_one] at h1
  refine le_of_tendsto_of_tendsto' h1 (tendsto_blend h hP hU hx) fun n => ?_
  have hb1 i : |(32^4 : ℝ)⁻¹ * energy D (i+4)| ≤ (32^4)⁻¹ * B := by
    rw [abs_mul, abs_of_pos (by positivity)]; gcongr; exact hB _
  have hb2 i : |C * ((4:ℝ)^i)⁻¹| ≤ |C| := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ ((4:ℝ)^i)⁻¹ by positivity)]
    exact mul_le_of_le_one_right (abs_nonneg C)
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have := hP.ratio_mono n (fun i => (abs_sub _ _).trans (add_le_add (hb1 i) (hb2 i))) hM hC
  rwa [hP.ratio_sub n hb1 hb2, ratio_mul_left, ratio_mul_left] at this

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
