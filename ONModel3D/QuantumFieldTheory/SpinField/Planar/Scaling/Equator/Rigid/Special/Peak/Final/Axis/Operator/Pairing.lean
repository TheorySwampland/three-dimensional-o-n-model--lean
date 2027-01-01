module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Axis.Operator.Statement

/-! Joint continuity follows from the uniform operator bound and continuity on each fixed vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis.Operator

open QFTInfra.Foundation (Point)
open MeasureTheory Set Metric Filter
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : Fin 7 → Point 2 → X →L[ℝ] ℝ} {K : Point 2 → X} {A : ℝ}

theorem pairing (hd : Response R) (hk : Kernel K) :
    Continuous (fun p : Point 2 × Point 2 => R 6 p.2 (K p.1)) := by
  obtain ⟨M,hm⟩ := hd.bound
  rw [continuous_iff_continuousAt]
  intro p
  have hp : Tendsto (fun q : Point 2 × Point 2 => M*‖K q.1-K p.1‖) (𝓝 p) (𝓝 0) := by
    have hu : Continuous (fun q : Point 2 × Point 2 => M*‖K q.1-K p.1‖) :=
      continuous_const.mul ((hk.continuous.comp continuous_fst).sub continuous_const).norm
    simpa using hu.tendsto p
  have hs : Tendsto (fun q : Point 2 × Point 2 => R 6 q.2 (K q.1-K p.1)) (𝓝 p) (𝓝 0) :=
    squeeze_zero_norm (fun q => ((R 6 q.2).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hm 6 q.2) (norm_nonneg _))) hp
  have hv : Continuous (fun q : Point 2 × Point 2 => R 6 q.2 (K p.1)) :=
    (hd.continuous 6 _).comp continuous_snd
  simpa only [ContinuousAt,map_sub,sub_add_cancel,zero_add] using hs.add (hv.tendsto p)

theorem integrable (hd : Response R) (hk : Kernel K) :
    Integrable (fun p : Point 2 × Point 2 => ramp p.1 p.2 * R 6 p.2 (K p.1))
      (volume.prod volume) := by
  have hc : Continuous (fun p : Point 2 × Point 2 => ramp p.1 p.2 * R 6 p.2 (K p.1)) :=
    ramp_continuous.mul (pairing hd hk)
  apply hc.integrable_of_hasCompactSupport
  have h := isCompact_closedBall (0 : Point 2) 1
  apply HasCompactSupport.of_support_subset_isCompact (h.prod h)
  rintro ⟨x,z⟩ hn
  refine ⟨mem_closedBall_zero_iff.mpr (le_of_not_gt fun hx => hn ?_),
    mem_closedBall_zero_iff.mpr (le_of_not_gt fun hz => hn ?_)⟩
  · simp [hk.support x hx]
  simp [hd.support 6 z hz]

theorem kernel_integrable (hk : Kernel K) (z : Point 2) :
    Integrable (fun x => ramp x z • K x) := by
  have hr : Continuous (fun x => ramp x z) := ramp_continuous.comp
    (continuous_id.prodMk continuous_const)
  apply (hr.smul hk.continuous).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point 2) 1)
  intro x hx
  exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun hn => hx (by simp [hk.support x hn]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis.Operator
end
