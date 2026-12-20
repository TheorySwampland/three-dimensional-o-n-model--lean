module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.TraceCutoff

/-! Orthogonal changes of the two variables leave the near-diagonal
term invariant in the limit. A two-point contact term is allowed.
The diagonal test sees only the integral of its trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationTestCLM rotationTestCLM_apply rotationPointEquiv hasCompactSupport_rotationTestCLM)
open scoped Topology NNReal

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)} {f : Test 2 2}

theorem JointConvergence.traceCut_zero (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hs : IsSpinSymmetric ν) (hp : HasPositiveSpinMoments ν)
    (ha : Vanishing a) (l : Fin 2 → Fin N) (hf : HasCompactSupport ⇑f)
    (hi : (∫ x, pairTrace f x) = 0) {s : ℕ} (hs' : 1 ≤ s) :
    M 2 l (traceCut s f hf) = 0 := by
  refine h.trace_zero ht hs hp ha l (pairTrace_smooth f).continuous (pairTrace_compact hf)
    hi ?_ (radialWindow_bound s) (traceCut_apply s hf)
  intro x hx
  have h1 : 1 ≤ (s:ℝ) := by exact_mod_cast hs'
  exact (radialWindow_support hx).trans (by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith))

theorem JointConvergence.pairCut_trace_zero (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hs : IsSpinSymmetric ν) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (ha : Vanishing a) (l : Fin 2 → Fin N) (hf : HasCompactSupport ⇑f)
    (hi : (∫ x, pairTrace f x) = 0) :
    Tendsto (fun s => M 2 l (pairCut s 0 1 f)) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hf (f.smooth ⊤) (by simp)
  obtain ⟨R,hR⟩ := hf.isBounded.exists_norm_le
  obtain ⟨C,_,hc⟩ := h.compact_control ht hp he
    (isCompact_closedBall (0 : Config 2 2) (R+1))
  have hu : Tendsto (fun s : ℕ => C * ((K:ℝ) * (s+1:ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa only [one_div,mul_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K:ℝ)).const_mul C
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [eventually_ge_atTop 1] with s hs'
  have hb := hc l (pairCut s 0 1 f - traceCut s f hf) ((K:ℝ) * (s+1:ℝ)⁻¹)
    (by positivity) (by
      intro x hx
      rw [Metric.mem_closedBall,dist_zero_right]
      by_cases hz : f x = 0
      · apply traceProduct_radius (s := s) (f := f) (fun y hy => hR _ (subset_tsupport f hy))
        intro hzero
        apply hx
        rw [sub_apply,pairCut_apply,hz,mul_zero,show traceCut s f hf x = 0 from hzero,sub_zero]
      · exact (hR x (subset_tsupport f hz)).trans (le_add_of_nonneg_right zero_le_one))
    (pairCut_traceCut_le s hf hK)
  rw [map_sub,h.traceCut_zero ht hs hp ha l hf hi hs',sub_zero] at hb
  exact hb

theorem integral_pairTrace_rotation (hf : HasCompactSupport ⇑f)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (hd : Q.det = 1) :
    (∫ x, pairTrace (rotationTestCLM Q hQ f - f) x) = 0 := by
  let T := rotationPointEquiv Q hQ
  have hm : MeasurePreserving T volume volume := by
    refine ⟨T.continuous.measurable,?_⟩
    change Measure.map Q.mulVec volume = volume
    rw [← Matrix.coe_mulVecLin,← Matrix.toLin'_apply',
      Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hd]; norm_num),hd,inv_one,
      abs_one,ENNReal.ofReal_one,one_smul]
  have hu : Integrable (pairTrace f) := (pairTrace_smooth f).continuous.integrable_of_hasCompactSupport
    (pairTrace_compact hf)
  change (∫ x, pairTrace f (T x) - pairTrace f x) = 0
  have hv : Integrable (fun x => pairTrace f (T x)) := hm.integrable_comp_of_integrable hu
  rw [integral_sub hv hu,
    hm.integral_comp T.toHomeomorph.measurableEmbedding,sub_self]

theorem JointConvergence.pair_rotation (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hs : IsSpinSymmetric ν) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (ha : Vanishing a) (l : Fin 2 → Fin N) (hf : HasCompactSupport ⇑f)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (hd : Q.det = 1) :
    Tendsto (fun s => M 2 l (rotationTestCLM Q hQ (pairCut s 0 1 f)) -
      M 2 l (pairCut s 0 1 f)) atTop (𝓝 0) := by
  have hk : HasCompactSupport ⇑(rotationTestCLM Q hQ f - f) :=
    (hasCompactSupport_rotationTestCLM Q hQ hf).sub hf
  simpa only [pairCut_rotate,map_sub] using
    h.pairCut_trace_zero ht hs hp he ha l hk (integral_pairTrace_rotation hf Q hQ hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
