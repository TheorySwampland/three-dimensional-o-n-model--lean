module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Harnack

/-! A test function whose Laplacian dominates the indicator of a fixed annulus
up to an error in a ball at distance `M`, of size `M⁻²`. A convex function of
the Newton kernel leaves an error in a shell at distance `M`, and the dual
Harnack comparison at scale one moves it into the ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor

open Filter Set Metric
open scoped Topology
open QuantumFieldTheory.SpinField.OrderedPhase
open Newton (Space axis laplacian)

/-- A smooth step from zero at one half to one at one. -/
def step (t : ℝ) : ℝ := Real.smoothTransition (2*t-1)

theorem contDiff_step : ContDiff ℝ 2 step :=
  (Real.smoothTransition.contDiff (n := 2)).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_deriv_step : ContDiff ℝ 1 (deriv step) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp (by simpa [one_add_one_eq_two] using contDiff_step)).2.2

theorem step_near {t : ℝ} (ht : t < 1/2 ∨ 1 < t) : ∃ c, step =ᶠ[𝓝 t] fun _ => c := by
  rcases ht with ht | ht
  · refine ⟨0,?_⟩
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.mp hs])
  · refine ⟨1,?_⟩
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.mp hs])

theorem deriv_step_eq_zero {t : ℝ} (ht : t < 1/2 ∨ 1 < t) :
    deriv step t = 0 ∧ deriv (deriv step) t = 0 := by
  obtain ⟨c,hc⟩ := step_near ht
  rw [hc.deriv_eq,hc.deriv.deriv_eq]
  simp

theorem exists_step_bound : ∃ B : ℝ, 0 ≤ B ∧
    ∀ t, |deriv step t| ≤ B ∧ |deriv (deriv step) t| ≤ B := by
  have h (t : ℝ) (ht : t ∉ Icc (1/2 : ℝ) 1) : t < 1/2 ∨ 1 < t := by
    by_contra hn
    push Not at hn
    exact ht hn
  obtain ⟨B,hB⟩ := contDiff_deriv_step.continuous.bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc fun t ht => (deriv_step_eq_zero (h t ht)).1)
  have hd := contDiff_deriv_step.continuous_deriv (by norm_num)
  obtain ⟨D,hD⟩ := hd.bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc fun t ht => (deriv_step_eq_zero (h t ht)).2)
  exact ⟨max B D,((norm_nonneg _).trans (hB 0)).trans (le_max_left _ _),fun t =>
    ⟨(hB t).trans (le_max_left _ _),(hD t).trans (le_max_right _ _)⟩⟩

/-- The profile of the fixed annulus: convex except near `T⁻¹`. -/
def tail (s₀ T s : ℝ) : ℝ := cube (s₀-s) * step (T*s)

theorem isProfile_tail {s₀ T : ℝ} (h0 : 0 < s₀) (hT : 0 < T) :
    IsProfile (tail s₀ T) (1/(2*T)) s₀ := by
  refine ⟨?_,by positivity,h0,fun s hs => ?_,fun s hs => ?_⟩
  · exact (contDiff_cube.comp (contDiff_const.sub contDiff_id)).mul
      (contDiff_step.comp (contDiff_const.mul contDiff_id))
  · rw [le_div_iff₀ (by positivity)] at hs
    rw [tail,step,Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]
  · rw [tail,cube,max_eq_right (sub_nonpos.mpr hs)]
    ring

theorem deriv_deriv_tail (s₀ T s : ℝ) : deriv (deriv (tail s₀ T)) s =
    6 * max (s₀-s) 0 * step (T*s) - 6 * (max (s₀-s) 0)^2 * (T * deriv step (T*s)) +
      (max (s₀-s) 0)^3 * (T^2 * deriv (deriv step) (T*s)) := by
  have hl (s : ℝ) : HasDerivAt (fun t => T*t) T s := by
    simpa using (hasDerivAt_id s).const_mul T
  have h1 (s : ℝ) : HasDerivAt (fun t => step (T*t)) (deriv step (T*s) * T) s :=
    ((contDiff_step.differentiable (by norm_num) (T*s)).hasDerivAt).comp s (hl s)
  have h2 (s : ℝ) : HasDerivAt (fun t => deriv step (T*t)) (deriv (deriv step) (T*s) * T) s :=
    ((contDiff_deriv_step.differentiable (by norm_num) (T*s)).hasDerivAt).comp s (hl s)
  have h3 (s : ℝ) : HasDerivAt (fun t => cube (s₀-t)) (-(3 * (max (s₀-s) 0)^2)) s :=
    (hasDerivAt_cube (s₀-s)).comp_const_sub s₀ s
  have h4 (s : ℝ) : HasDerivAt (fun t => 3 * (max (s₀-t) 0)^2) (-(6 * max (s₀-s) 0)) s :=
    (hasDerivAt_cube_deriv (s₀-s)).comp_const_sub s₀ s
  have h5 : deriv (tail s₀ T) = fun s =>
      -(3 * (max (s₀-s) 0)^2) * step (T*s) + cube (s₀-s) * (deriv step (T*s) * T) :=
    funext fun s => ((h3 s).mul (h1 s)).deriv
  have h6 := (((h4 s).neg.mul (h1 s)).add ((h3 s).mul ((h2 s).mul_const T))).deriv
  rw [h5]
  refine Eq.trans h6 ?_
  simp only [cube,Pi.neg_apply]
  ring

/-- The convex part, with its error in a shell at distance `T`. -/
theorem exists_shell {a L : ℝ} (ha : 0 < a) (hL : a < L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, L < T → ∃ φ : Space → ℝ, IsTest φ ∧ ∀ x : Space,
      mark {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ L} x ≤
        laplacian φ x + K / T^2 * mark {x | T ≤ ‖x‖ ∧ ‖x‖ ≤ 2*T} x := by
  obtain ⟨B,hB0,hB⟩ := exists_step_bound
  have hL0 : 0 < L := ha.trans hL
  obtain ⟨c,hcd⟩ : ∃ c, c = 6 * (1/a) * (1/L)^4 := ⟨_,rfl⟩
  have hc : 0 < c := by rw [hcd]; positivity
  obtain ⟨D,hDd⟩ : ∃ D, D = 6 * (2/a)^2 * (B/L) + (2/a)^3 * B := ⟨_,rfl⟩
  have hD : 0 ≤ D := by rw [hDd]; positivity
  refine ⟨c⁻¹*D,by positivity,fun T hT => ?_⟩
  have hT0 : 0 < T := hL0.trans hT
  have hp := isProfile_tail (s₀ := 2/a) (by positivity) hT0
  have ht : IsTest (radial 0 (tail (2/a) T)) :=
    ⟨hp.contDiff_radial 0,hp.compact_radial 0,hp.radial_near 0⟩
  suffices hm : ∀ x : Space, c * mark {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ L} x ≤
      laplacian (radial 0 (tail (2/a) T)) x + D / T^2 * mark {x | T ≤ ‖x‖ ∧ ‖x‖ ≤ 2*T} x by
    obtain ⟨ψ,hψ,h⟩ := exists_test_of_mul hc ht hm
    exact ⟨ψ,hψ,fun x => by rw [mul_div_assoc,mul_assoc]; exact h x⟩
  intro x
  rw [hp.laplacian_radial,sub_zero,deriv_deriv_tail]
  have hN : 0 ≤ ‖x‖⁻¹ := inv_nonneg.mpr (norm_nonneg x)
  generalize hNd : ‖x‖⁻¹ = N at hN ⊢
  have hm0 : 0 ≤ max (2/a-N) 0 := le_max_right _ _
  have hm1 : max (2/a-N) 0 ≤ 2/a := max_le (by linarith) (by positivity)
  have hs0 : 0 ≤ step (T*N) := Real.smoothTransition.nonneg _
  by_cases hx : T ≤ ‖x‖ ∧ ‖x‖ ≤ 2*T
  · have h1 : mark {x : Space | a ≤ ‖x‖ ∧ ‖x‖ ≤ L} x = 0 :=
      indicator_of_notMem (fun h => by linarith [h.2,hx.1]) _
    have h2 : mark {x : Space | T ≤ ‖x‖ ∧ ‖x‖ ≤ 2*T} x = 1 := indicator_of_mem hx _
    have h3 : N ≤ T⁻¹ := by rw [← hNd]; exact (inv_le_inv₀ (hT0.trans_le hx.1) hT0).mpr hx.1
    have h4 : T * deriv step (T*N) ≤ T^2 * (B/L) := by
      have h5 : T * deriv step (T*N) ≤ T * B :=
        mul_le_mul_of_nonneg_left (abs_le.mp (hB (T*N)).1).2 hT0.le
      refine h5.trans ?_
      rw [sq,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hT0.le
      rw [mul_div_assoc',le_div_iff₀ hL0,mul_comm]
      exact mul_le_mul_of_nonneg_right hT.le hB0
    have h5 : -(T^2 * B) ≤ T^2 * deriv (deriv step) (T*N) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (abs_le.mp (hB (T*N)).2).1 (by positivity)
    have h6 : 6 * (max (2/a-N) 0)^2 * (T * deriv step (T*N)) ≤ 6 * (2/a)^2 * (T^2 * (B/L)) :=
      (mul_le_mul_of_nonneg_left h4 (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))
    have h7 : -((2/a)^3 * (T^2 * B)) ≤ (max (2/a-N) 0)^3 * (T^2 * deriv (deriv step) (T*N)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (by positivity))
      rw [mul_neg,neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (by gcongr) (by positivity)
    have h8 : 0 ≤ 6 * max (2/a-N) 0 * step (T*N) := by positivity
    have h9 : D / T^2 = D * T^2 * T⁻¹^4 := by field_simp
    have h10 : D * T^2 * N^4 ≤ D * T^2 * T⁻¹^4 := by gcongr
    have h11 : -(D * T^2) ≤ 6 * max (2/a-N) 0 * step (T*N) -
        6 * (max (2/a-N) 0)^2 * (T * deriv step (T*N)) +
          (max (2/a-N) 0)^3 * (T^2 * deriv (deriv step) (T*N)) := by
      rw [hDd]
      linarith
    have h12 := mul_le_mul_of_nonneg_right h11 (pow_nonneg hN 4)
    rw [h1,h2,mul_zero,mul_one,h9]
    linarith
  · have h2 : mark {x : Space | T ≤ ‖x‖ ∧ ‖x‖ ≤ 2*T} x = 0 := indicator_of_notMem hx _
    have h3 : T*N < 1/2 ∨ 1 < T*N := by
      rcases (norm_nonneg x).eq_or_lt with h0 | h0
      · left
        rw [← hNd,← h0,inv_zero,mul_zero]
        norm_num
      · rw [← hNd,← div_eq_mul_inv,div_lt_div_iff₀ h0 two_pos,lt_div_iff₀ h0]
        by_contra hn
        push Not at hn
        exact hx ⟨by linarith [hn.2],by linarith [hn.1]⟩
    rw [h2,(deriv_step_eq_zero h3).1,(deriv_step_eq_zero h3).2]
    simp only [mul_zero,sub_zero,add_zero]
    by_cases hK : a ≤ ‖x‖ ∧ ‖x‖ ≤ L
    · have h1 : mark {x : Space | a ≤ ‖x‖ ∧ ‖x‖ ≤ L} x = 1 := indicator_of_mem hK _
      have h0 : 0 < ‖x‖ := ha.trans_le hK.1
      have h4 : 1/L ≤ N := by
        rw [← hNd,one_div]
        exact (inv_le_inv₀ hL0 h0).mpr hK.2
      have h5 : N ≤ 1/a := by
        rw [← hNd,one_div]
        exact (inv_le_inv₀ h0 ha).mpr hK.1
      have h6 : 1 < T*N := by
        rw [← hNd,← div_eq_mul_inv,lt_div_iff₀ h0]
        linarith [hK.2]
      have h7 : step (T*N) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      have h8 : 1/a ≤ max (2/a-N) 0 := by
        refine le_max_of_le_left ?_
        have : 2/a = 1/a + 1/a := by ring
        linarith
      rw [h1,h7,mul_one,mul_one,hcd]
      gcongr
    · have h1 : mark {x : Space | a ≤ ‖x‖ ∧ ‖x‖ ≤ L} x = 0 := indicator_of_notMem hK _
      rw [h1,mul_zero]
      positivity

/-- The indicator of an annulus is at most a Laplacian plus `C/M²` on a ball at distance `M`. -/
theorem exists_potential {a L : ℝ} (ha : 0 < a) (hL : a < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 1 ≤ M → ∃ φ : Space → ℝ, ContDiff ℝ 2 φ ∧ HasCompactSupport φ ∧
      (0 : Space) ∉ tsupport φ ∧ ∀ x : Space, (if a ≤ ‖x‖ ∧ ‖x‖ ≤ L then (1:ℝ) else 0) ≤
        laplacian φ x + C / M^2 * (if ‖x - M • axis 0‖ ≤ M / 4 then 1 else 0) := by
  classical
  have hL0 : 0 < L := ha.trans hL
  obtain ⟨K,hK,hs⟩ := exists_shell ha hL
  have hc : IsCompact {x : Space | 2*L ≤ ‖x‖ ∧ ‖x‖ ≤ 2*(2*L)} := by
    refine (isCompact_closedBall (0 : Space) (2*(2*L))).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    exact hx.2
  have hz : (0 : Space) ∉ {x : Space | 2*L ≤ ‖x‖ ∧ ‖x‖ ≤ 2*(2*L)} := fun h => by
    have := h.1
    rw [norm_zero] at this
    linarith
  have hp : axis 0 ≠ 0 := norm_pos_iff.mp (by simp [axis])
  obtain ⟨ψ,hψ,D,hD,hd⟩ := below_of_isCompact hc hz hp (show (0 : ℝ) < 1/4 by norm_num)
  refine ⟨K/(2*L)^2*D+1,by positivity,fun M hM => ?_⟩
  have hM0 : 0 < M := one_pos.trans_le hM
  obtain ⟨φ,hφ,h⟩ := hs (2*L*M) (by nlinarith)
  have hr := hψ.rescale (inv_ne_zero hM0.ne')
  have ht := hφ.add_mul hr (K/(2*L)^2)
  refine ⟨_,ht.smooth,ht.compact,notMem_tsupport_iff_eventuallyEq.mpr ht.away,fun x => ?_⟩
  rw [laplacian_add_mul hφ.smooth hr.smooth,laplacian_rescale hψ.smooth]
  have hn : ‖M⁻¹ • x‖ = M⁻¹ * ‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hM0.le)]
  have h1 : mark {x : Space | 2*L*M ≤ ‖x‖ ∧ ‖x‖ ≤ 2*(2*L*M)} x =
      mark {x : Space | 2*L ≤ ‖x‖ ∧ ‖x‖ ≤ 2*(2*L)} (M⁻¹ • x) := by
    simp only [mark,indicator_apply,mem_ofPred_eq,hn]
    refine if_congr (and_congr ?_ ?_) rfl rfl
    · rw [le_inv_mul_iff₀ hM0,mul_comm M]
    · rw [inv_mul_le_iff₀ hM0]
      ring_nf
  have h2 : mark (closedBall (axis 0) (1/4)) (M⁻¹ • x) =
      if ‖x - M • axis 0‖ ≤ M / 4 then 1 else 0 := by
    have h3 : M⁻¹ • x - axis 0 = M⁻¹ • (x - M • axis 0) := by
      rw [smul_sub,inv_smul_smul₀ hM0.ne']
    simp only [mark,indicator_apply,mem_closedBall,dist_eq_norm,h3]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hM0.le)]
    refine if_congr ?_ rfl rfl
    rw [inv_mul_le_iff₀ hM0,mul_one_div]
  have h4 := h x
  have h5 := mul_le_mul_of_nonneg_left (hd (M⁻¹ • x)) (show 0 ≤ K/(2*L*M)^2 by positivity)
  rw [← h1,h2] at h5
  have h6 : mark {x : Space | a ≤ ‖x‖ ∧ ‖x‖ ≤ L} x =
      if a ≤ ‖x‖ ∧ ‖x‖ ≤ L then 1 else 0 := by
    simp only [mark,indicator_apply,mem_ofPred_eq]
  rw [h6] at h4
  have h7 : 0 ≤ if ‖x - M • axis 0‖ ≤ M / 4 then (1:ℝ) else 0 := by split_ifs <;> norm_num
  have h8 : K/(2*L*M)^2 = K/(2*L)^2 * M⁻¹^2 := by field_simp
  have h9 : (K/(2*L)^2*D+1)/M^2 = K/(2*L*M)^2 * D + 1/M^2 := by field_simp
  have h10 := mul_nonneg (show 0 ≤ 1/M^2 by positivity) h7
  rw [h9,add_mul]
  rw [h8] at h4 h5 ⊢
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor
end
