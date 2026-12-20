module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PairKernel
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Riemann
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A two-leg test of the form H(x) ψ(y−x) factors after changing
from the second position to its displacement. A vanishing integral
of H kills this term without taking a limit of the pair mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)}
  {H ψ : Point 2 → ℂ} {f : Test 2 2}

theorem exists_grid_majorant (hc : Continuous H) (hk : HasCompactSupport H) :
    ∃ g : RealTest, ∀ x, ‖H x‖ ≤ ‖g x‖ := by
  obtain ⟨r,hr⟩ := hk.isBounded.exists_norm_le
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  let b : ContDiffBump (0 : Point 2) := ⟨|r|+1,|r|+2,by positivity,by linarith⟩
  refine ⟨D • (b.hasCompactSupport.toSchwartzMap b.contDiff : RealTest),fun x => ?_⟩
  by_cases hx : H x = 0
  · rw [hx,norm_zero]
    exact norm_nonneg _
  have hx' := subset_tsupport H hx
  have h1 : b x = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hr x hx').trans ((le_abs_self r).trans (le_add_of_nonneg_right zero_le_one))
  change ‖H x‖ ≤ ‖D * b x‖
  rw [h1,mul_one,Real.norm_eq_abs]
  exact (hD _ hx').trans (le_abs_self _)

theorem pairMass_factor (ht : IsTranslationInvariant ν) (b : Spacing) (l : Fin 2 → Fin N)
    (hψ : ∀ x, ψ x ≠ 0 → ‖x‖ ≤ 1/2) (hf : ∀ x, f x = H (x 0) * ψ (x 1-x 0)) :
    (∑' z, jointTerm ν b l f z) =
      pairMass ν b l ψ * ∑' x, H (latticePoint b.val x) := by
  let W := jointTerm ν b l f ∘ pairDisplacement
  have hW : Summable W := pairDisplacement.summable_iff.mpr (summable_jointTerm _ _ _ _)
  have he (x d : Site) : W (x,d) =
      ((jointWeight ν b l ![0,d] : ℂ) * ψ (latticePoint b.val d)) * H (latticePoint b.val x) := by
    have ht' : latticePoint b.val (x+d) - latticePoint b.val x = latticePoint b.val d := by
      funext i
      simp [latticePoint,mul_add]
    rw [show W (x,d) = jointTerm ν b l f (pairDisplacement (x,d)) from rfl,
      jointTerm,jointWeight_displacement ht,hf]
    simp [jointPoint,pairDisplacement,ht',mul_comm,mul_assoc]
  rw [← pairDisplacement.tsum_eq (jointTerm ν b l f)]
  change (∑' z, W z) = _
  rw [hW.tsum_prod,← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simp only [he,pairMass,Finset.sum_mul]
  apply tsum_eq_sum
  intro d hd
  have hz : ψ (latticePoint b.val d) = 0 := by
    by_contra h
    apply hd
    rw [mem_box_norm]
    have hu := hψ _ h
    rw [norm_sample_site] at hu
    have hm : 0 < (meshRadius b:ℝ) := Nat.cast_pos.mpr (meshRadius_pos _)
    have hv := (inv_le_iff_one_le_mul₀ hm).mp (inv_meshRadius_le b)
    apply le_of_mul_le_mul_left _ b.property
    linarith
  rw [hz,mul_zero,zero_mul]

theorem JointConvergence.trace_zero (h : JointConvergence ν a M L)
    (ht : IsTranslationInvariant ν) (hs : IsSpinSymmetric ν) (hp : HasPositiveSpinMoments ν)
    (ha : Vanishing a) (l : Fin 2 → Fin N) (hc : Continuous H) (hk : HasCompactSupport H)
    (hi : (∫ x, H x) = 0) (hψ : ∀ x, ψ x ≠ 0 → ‖x‖ ≤ 1/2)
    (hψ' : ∀ x, ‖ψ x‖ ≤ 1) (hf : ∀ x, f x = H (x 0) * ψ (x 1-x 0)) :
    M 2 l f = 0 := by
  have := h.neBot
  obtain ⟨g,hg⟩ := exists_grid_majorant hc hk
  have hg' := (tendsto_grid ha hc g hg).comp (jointFilter_fst.mono_left h.le)
  rw [hi] at hg'
  have hu := hg'.norm.const_mul 8
  rw [norm_zero,mul_zero] at hu
  refine tendsto_nhds_unique (h.tsum l f) (squeeze_zero_norm' ?_ hu)
  filter_upwards with p
  let b := a p.1
  change ‖∑' z, jointTerm ν b l f z‖ ≤
    8 * ‖∑' x, b.val^3 • H (latticePoint b.val x)‖
  rw [pairMass_factor ht b l hψ hf,norm_mul]
  simp only [Complex.real_smul,tsum_mul_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg b.property.le 3),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pairMass_le hs ht hp b l hψ') (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
