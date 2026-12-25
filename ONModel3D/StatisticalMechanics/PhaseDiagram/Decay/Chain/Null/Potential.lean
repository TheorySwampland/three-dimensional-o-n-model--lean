module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Calm
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Window

/-! The Newton potential of a collar outside it is that of its center: the cut of the kernel at
the radius `M` leaves an error of order `1 / M`. On the lattice the potentials of the center
and of the sampled collar agree beyond a plane, item 5 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric Set
open Tensor (point corner norm_corner_le point_sub abs_apply_le norm_point_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space laplacian)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {δ γ : ℝ} {u y : Space} {L : ℕ}

theorem collar_pair (hδ : 0 < δ) (hγ : 0 < γ) (hy : 3 / 2 * δ < ‖y - u‖)
    (h : ∀ x, ‖x - u‖ ≤ 3 / 2 * δ → γ ≤ ‖x - y‖) :
    ∫ x, collar δ (x - u) * (max γ ‖x - y‖)⁻¹ = ‖y - u‖⁻¹ := by
  obtain ⟨K,hK,-,hfar⟩ := exists_window_bound
  let g (x : Space) : ℝ := (max γ ‖x - y‖)⁻¹
  have hm (x : Space) : 0 < max γ ‖x - y‖ := lt_max_of_lt_left hγ
  have hg : Continuous g := (continuous_const.max (continuous_shift_norm y)).inv₀ fun x => (hm x).ne'
  have hgn (x : Space) : 0 ≤ g x := (inv_pos.mpr (hm x)).le
  let V := volume.real (ball (0:Space) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  have key (M : ℝ) (hM : 2 * (‖u‖ + 2 * δ) + 2 * ‖y‖ + 2 * γ ≤ M) :
      |‖y - u‖⁻¹ - ∫ x, collar δ (x - u) * g x| ≤ 27 / 4 * (K * V) / M := by
    have hu := norm_nonneg u
    have hyn := norm_nonneg y
    have hM0 : 0 < M := by linarith
    have hM1 : 2 * (‖u‖ + 2 * δ) ≤ M := by linarith
    have hreg := far_region (M := M) (u := u) hδ (by linarith)
    have hf0 (x : Space) (hx : ¬ (M ≤ ‖x - 0‖ ∧ ‖x - 0‖ ≤ 3 / 2 * M)) : far δ M u x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h1 => hx (hreg h1)
    have hdist (x : Space) (hx : M ≤ ‖x - 0‖) : M / 2 ≤ ‖x - y‖ := by
      rw [sub_zero] at hx
      linarith [norm_le_norm_sub_add x y]
    let ψ : Space → ℝ := fun x => cap M (x - 0) * source δ (x - u)
    have hψ : ContDiff ℝ 2 ψ := (contDiff_shift (contDiff_cap M) 0).mul (contDiff_kernel hδ u)
    have hψc : HasCompactSupport ψ := by
      refine .of_support_subset_isCompact (isCompact_closedBall 0 (3 / 2 * M)) fun x hx => ?_
      by_contra h1
      rw [mem_closedBall_zero_iff,not_le] at h1
      exact hx (by simp only [ψ,sub_zero,cap_zero hM0 h1.le,zero_mul])
    have hsum (x : Space) : far δ M u x * g x + collar δ (x - u) * g x =
        -(4 * Real.pi)⁻¹ * (laplacian ψ x * ‖x - y‖⁻¹) := by
      have h1 : far δ M u x + collar δ (x - u) = -(4 * Real.pi)⁻¹ * laplacian ψ x :=
        sub_add_cancel _ _
      rw [← add_mul,← mul_assoc,← h1]
      by_cases h2 : γ ≤ ‖x - y‖
      · simp only [g,max_eq_right h2]
      · rw [hf0 x fun h3 => h2 (by linarith [hdist x h3.1]),
          collar_zero hδ (not_le.mp fun h3 => h2 (h x h3))]
        simp only [add_zero,zero_mul]
    have hcomp {f : Space → ℝ} {r : ℝ} (hf : Continuous f) (h1 : ∀ x, f x ≠ 0 → ‖x‖ ≤ r) :
        Integrable fun x => f x * g x :=
      (hf.mul hg).integrable_of_hasCompactSupport
        (.of_support_subset_isCompact (isCompact_closedBall 0 r) fun x hx =>
          mem_closedBall_zero_iff.mpr (h1 x (left_ne_zero_of_mul hx)))
    have hi1 : Integrable fun x => far δ M u x * g x := hcomp (r := 3 / 2 * M)
      (continuous_far hδ M u) fun x hx => by
        have h1 := (not_not.mp fun h2 => hx (hf0 x h2)).2
        rwa [sub_zero] at h1
    have hi2 : Integrable fun x => collar δ (x - u) * g x := hcomp (r := ‖u‖ + 3 / 2 * δ)
      (continuous_collar hδ u) fun x hx => by
        have h1 := not_lt.mp fun h2 => hx (collar_zero hδ h2)
        linarith [norm_le_norm_sub_add x u]
    have h1 := integral_add hi1 hi2
    simp only [hsum] at h1
    rw [integral_const_mul,Tensor.integral_laplacian_inv hψ hψc] at h1
    have h2 : ψ y = ‖y - u‖⁻¹ := by
      simp only [ψ,sub_zero]
      rw [cap_one hM0 (by linarith),source_eq hδ hy.le,one_mul]
    have h3 : -(4 * Real.pi)⁻¹ * (-(4 * Real.pi) * ψ y) = ‖y - u‖⁻¹ := by
      rw [h2]
      have := Real.pi_pos
      field_simp
    rw [h3] at h1
    rw [h1,add_sub_cancel_right]
    have h4 : ∫ x in closedBall (0:Space) (3 / 2 * M), far δ M u x * g x =
        ∫ x, far δ M u x * g x := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hf0 x fun h5 => hx (mem_closedBall_zero_iff.mpr (by simpa using h5.2)),zero_mul]
    rw [← h4,← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := K / M ^ 3 * (M / 2)⁻¹)
      measure_closedBall_lt_top fun x _ => ?_).trans_eq ?_
    · by_cases h5 : M ≤ ‖x - 0‖ ∧ ‖x - 0‖ ≤ 3 / 2 * M
      · rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hgn x)]
        refine mul_le_mul (hfar δ M u x hδ hM1) ?_ (hgn x) (by positivity)
        exact inv_anti₀ (by positivity) ((hdist x h5.1).trans (le_max_right _ _))
      · rw [hf0 x h5,zero_mul,norm_zero]
        positivity
    · rw [Measure.addHaar_real_closedBall _ _ (by positivity),finrank_euclideanSpace_fin]
      change K / M ^ 3 * (M / 2)⁻¹ * ((3 / 2 * M) ^ 3 * V) = _
      field_simp
      ring
  have h1 : |‖y - u‖⁻¹ - ∫ x, collar δ (x - u) * g x| ≤ 0 :=
    ge_of_tendsto (tendsto_const_nhds.div_atTop tendsto_id)
      ((eventually_ge_atTop (2 * (‖u‖ + 2 * δ) + 2 * ‖y‖ + 2 * γ)).mono key)
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp h1)).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
