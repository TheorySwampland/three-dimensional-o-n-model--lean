module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactTensor
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tensor
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Uniformity in the contact radius uses the order-zero estimate
on weighted tests. No derivative of the shrinking cutoff enters the
bound, so the same dense approximation works for every radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation Set
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationTestCLM clusterTensor clusterTensor_apply)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)} {n m : ℕ}

theorem linear_limit_zero_of_dense (U : ℕ → Test 2 n →ₗ[ℂ] ℂ)
    {b : Test 2 n → ℝ} (hb : Tendsto b (𝓝 0) (𝓝 0))
    (hu : ∀ s f, ‖U s f‖ ≤ b f) {S : Set (Test 2 n)} (hd : Dense S)
    (hz : ∀ f ∈ S, Tendsto (fun s => U s f) atTop (𝓝 0)) (f : Test 2 n) :
    Tendsto (fun s => U s f) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := half_pos hε
  have ht : Tendsto (fun g => f-g) (𝓝 f) (𝓝 0) := by
    simpa only [sub_self,id_eq] using (tendsto_const_nhds (x := f)).sub
      (tendsto_id : Tendsto id (𝓝 f) (𝓝 f))
  have hsmall : ∀ᶠ g in 𝓝 f, b (f-g) < ε/2 := (hb.comp ht).eventually (gt_mem_nhds he)
  obtain ⟨g,hg,hb'⟩ := ((mem_closure_iff_frequently.mp (hd f)).and_eventually hsmall).exists
  filter_upwards [Metric.tendsto_nhds.mp (hz g hg) _ he] with s hs
  have hx := (hu s (f-g)).trans_lt hb'
  rw [map_sub,← dist_eq_norm] at hx
  exact (dist_triangle _ (U s g) _).trans_lt (by linarith only [hx,hs])

theorem JointConvergence.pairCut_bound (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    (l : Fin n → Fin N) (i j : Fin n) (s : ℕ) (f : Test 2 n) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x, ‖f x‖ ≤ B * ∏ k, decay (x k)) :
    ‖M n l (pairCut s i j f)‖ ≤ growthConstant * (n.factorial : ℝ)^2 * B :=
  h.decay_bound ht hp he l _ hB fun x => (norm_pairCut_le _ _ _ _ _).trans (hf x)

theorem JointConvergence.contactDefect_le (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν)
    (l : Fin n → Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (i j : Fin n) (s : ℕ) (f : Test 2 n) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hf : ∀ x, ‖f x‖ ≤ B * ∏ k, decay (x k))
    (hr : ∀ x, ‖rotationTestCLM Q hQ f x‖ ≤ D * ∏ k, decay (x k)) :
    ‖contactDefect M l Q hQ i j s f‖ ≤ growthConstant * (n.factorial : ℝ)^2 * (D + B) := by
  rw [contactDefect_apply,pairCut_rotate,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (h.pairCut_bound ht hp he l i j s _ hD hr)
    (h.pairCut_bound ht hp he l i j s _ hB hf))

theorem weighted_cluster_zero (f : Test 2 m) (g : Test 2 n) (x : Config 2 (m+n)) :
    ‖clusterTensor f g 0 x‖ ≤ (growthSeminorm (m*4) f * growthSeminorm (n*4) g) *
      ∏ k, decay (x k) := by
  simp only [clusterTensor_apply,sub_zero,norm_mul,Fin.prod_univ_add]
  rw [mul_mul_mul_comm]
  exact mul_le_mul (weighted_joint_le f (fun i => x (Fin.castAdd n i)))
    (weighted_joint_le g (fun j => x (Fin.natAdd m j))) (norm_nonneg _)
    ((norm_nonneg _).trans (weighted_joint_le _ _))

theorem tendsto_rotated_growth_zero (n : ℕ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) :
    Tendsto (fun f : Test 2 n => growthSeminorm (n*4) (rotationTestCLM Q hQ f)) (𝓝 0) (𝓝 0) :=
  (tendsto_growth_zero n (n*4)).comp (by
    simpa only [map_zero] using (rotationTestCLM (n := n) Q hQ).continuous.tendsto 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
