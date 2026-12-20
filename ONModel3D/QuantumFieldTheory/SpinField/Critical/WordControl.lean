module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.WordProduct
import NonzeroQFT.OSEnvelope

/-! A weighted estimate for a pair of blocks. In particular, mean-square
approximation of the readings is uniform over all translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (growthSeminorm_le_schwartzSeminorm)
open scoped Topology

variable {N : ℕ+} {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)}

theorem JointConvergence.decay_bound (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    (l : Fin n → Fin N) (f : Test 2 n) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x, ‖f x‖ ≤ c * ∏ j, decay (x j)) :
    ‖M n l f‖ ≤ growthConstant * (n.factorial : ℝ)^2 * c := by
  have := h.neBot
  apply le_of_tendsto (h.tendsto n l f).norm
  filter_upwards with p
  let S := box p.2
  let b := a p.1
  let w (z : Fin n → ↥S) := jointWeight ν b l (fun i => (z i).val)
  let x (z : Fin n → ↥S) := jointPoint b (fun i => (z i).val)
  have hw (z) : 0 ≤ w z := hp.jointWeight_nonneg b l _
  have hb : (∑ z, w z * ∏ j, decay (x z j)) ≤ growthConstant * (n.factorial : ℝ)^2 :=
    (weighted_product_eq_joint ν b S l (fun _ => decay)).symm.trans_le
      (he.integral_decay_product_le ht hp.twoPoint_nonneg b S l)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hc)
  rw [jointSum_apply, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun z _ => ?_
  change ‖(w z : ℂ) * f (x z)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw z)]
  exact (mul_le_mul_of_nonneg_left (hf (x z)) (hw z)).trans_eq (by ring)

theorem weighted_doubleTest (f : Test 2 n) (x : Config 2 (n+n)) :
    ‖doubleTest f x‖ ≤ (growthSeminorm (n*4) f)^2 * ∏ j, decay (x j) := by
  rw [doubleTest_apply, norm_mul, RCLike.norm_conj, Fin.prod_univ_add, sq, mul_mul_mul_comm]
  exact mul_le_mul (weighted_joint_le f (fun i => x (Fin.castAdd n i)))
    (weighted_joint_le f (fun j => x (Fin.natAdd n j))) (norm_nonneg _)
    ((norm_nonneg _).trans (weighted_joint_le _ _))

theorem tendsto_growth_zero (n p : ℕ) :
    Tendsto (fun f : Test 2 n => growthSeminorm p f) (𝓝 0) (𝓝 0) := by
  let q : Seminorm ℂ (Test 2 n) :=
    (Finset.Iic (p,p)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2)
  have hq : Continuous q :=
    (schwartz_withSeminorms ℂ (Config 2 n) ℂ).continuous_finsetSup_seminorm _
  let c := Real.sqrt (1 + (n : ℝ) * ((2 : ℕ) + (1 : ℝ))) ^ p
  refine squeeze_zero (growth_nonneg p) (growthSeminorm_le_schwartzSeminorm p) ?_
  simpa only [map_zero, mul_zero] using
    (((hq.const_mul ((2:ℝ)^p)).const_mul c).tendsto 0)

theorem JointConvergence.wordSquare_zero (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    (l : Fin n → Fin N) :
    Tendsto (Critical.wordSquare M l) (𝓝 0) (𝓝 0) := by
  let C := growthConstant * ((n+n).factorial : ℝ)^2
  have hb (f : Test 2 n) : Critical.wordSquare M l f ≤ C * (growthSeminorm (n*4) f)^2 :=
    (Complex.re_le_norm _).trans (h.decay_bound ht hp he _ _ (sq_nonneg _) (weighted_doubleTest f))
  refine squeeze_zero (h.wordSquare_nonneg l) hb ?_
  simpa only [zero_pow (by decide : 2 ≠ (0:ℕ)), mul_zero] using
    (((tendsto_growth_zero n (n*4)).pow 2).const_mul C)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
