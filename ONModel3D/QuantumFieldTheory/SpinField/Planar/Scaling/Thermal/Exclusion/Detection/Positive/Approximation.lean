module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Mask

/-! A positive form on one square admits continuous finite-rank
realizations with the same bound. The two kernel arguments share
one smoothing, so the same construction works for the adjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

variable {I : Type} [Fintype I] {S : Smoother I} {ε δ : ℝ}

theorem Narrow.norm (hs : Narrow S δ) (he : 0 ≤ ε) (f : Test I)
    (hf : ∀ x y, dist x y < δ → dist (f x) (f y) < ε) :
    ‖S.smooth f - f‖ ≤ ε := by
  refine (ContinuousMap.norm_le _ he).mpr fun x => ?_
  let w (y) := S.value (x,y)
  have hw : Continuous w := S.continuous.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable w (prior I) :=
    hw.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun y => w y * f y) (prior I) :=
    (hw.fun_mul f.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz : (∫ y, w y ∂prior I) = 1 := S.mass x
  change ‖S.smooth f x - f x‖ ≤ ε
  rw [S.smooth_apply]
  have h : f x = ∫ y, w y * f x ∂prior I := by rw [integral_mul_const,hz,one_mul]
  change ‖(∫ y, w y * f y ∂prior I) - f x‖ ≤ ε
  rw [h, ← integral_sub hj (hi.mul_const (f x))]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (hj.sub (hi.mul_const (f x))).norm (hi.mul_const ε) ?_).trans_eq ?_)
  · intro y
    change ‖w y * f y - w y * f x‖ ≤ w y * ε
    by_cases h : dist x y < δ
    · rw [← mul_sub,norm_mul,Real.norm_of_nonneg (show 0 ≤ w y from S.positive _)]
      refine mul_le_mul_of_nonneg_left ?_ (S.positive _)
      rw [← dist_eq_norm,dist_comm]
      exact (hf x y h).le
    · rw [show w y = 0 from hs x y (not_lt.mp h)]
      simp
  · rw [integral_mul_const,hz,one_mul]

open scoped Topology

theorem Smoother.sequence (I : Type) [Fintype I] :
    ∃ S : ℕ → Smoother I, (∀ n, FiniteRank (S n).toKernel) ∧
      ∀ f : Test I, Tendsto (fun n => (S n).smooth f) atTop (𝓝 f) := by
  choose S hS h using fun n : ℕ => Smoother.exists_narrow I
    (by positivity : (0:ℝ) < 1 / (n+1:ℝ))
  refine ⟨S,hS,fun f => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨δ,hδ,hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (half_pos hε)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hδ] with n hn
  rw [dist_eq_norm]
  exact lt_of_le_of_lt ((h n).norm (half_pos hε).le f
    fun _ _ ht => hf (ht.trans_le hn)) (half_lt_self hε)

theorem Form.approximation {B : Form I} {M : ℝ} (h : B.Controlled M) (hM : 0 ≤ M) :
    ∃ K : ℕ → Kernel I, (∀ n, FiniteRank (K n) ∧ (K n).Bound M) ∧
      ∀ f g : Test I,
        Tendsto (fun n => ∫ x, (K n).act g x * f x ∂prior I) atTop (𝓝 (B.pairing f g)) := by
  obtain ⟨S,hS,hlim⟩ := Smoother.sequence I
  refine ⟨fun n => B.sandwich (S n),fun n => ⟨(hS n).sandwich _, B.bound _ hM h⟩,?_⟩
  intro f g
  simp_rw [B.pairing_eq]
  have hc : Continuous (fun z : Test I × Test I => B.pairing z.1 z.2) :=
    (B.pairing.continuous.comp continuous_fst).clm_apply continuous_snd
  exact (hc.tendsto (f,g)).comp ((hlim f).prodMk_nhds (hlim g))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
