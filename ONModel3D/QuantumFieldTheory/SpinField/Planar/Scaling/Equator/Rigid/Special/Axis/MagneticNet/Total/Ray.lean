module

public import UniqueCFT.Conformal.Domain.Tube
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Convergence at the Euclidean point of a ray from its real-time
values. Individual upper-plane bounds may grow with the cutoff.
The common bound is needed only on the real line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open UniqueCFT.Diamond.Domain (UpperBound)
open Filter MeasureTheory Complex Metric Set
open scoped Topology Real

private def rayMap (z : ℂ) : ℂ := I * (1+z) / (1-z)

private theorem rayMap_im (z : ℂ) : (rayMap z).im = (1 - ‖z‖^2) / normSq (1-z) := by
  simp only [rayMap,div_im,mul_re,mul_im,add_re,add_im,sub_re,sub_im,one_re,one_im,
    I_re,I_im,← normSq_eq_norm_sq,← sub_div]
  congr 1
  rw [normSq_apply]
  ring

private theorem rayMap_real (t : ℝ) :
    ∃ s : ℝ, rayMap (circleMap 0 1 t) = (s:ℂ) := by
  have hz : ‖circleMap 0 1 t‖ = 1 := by
    simp
  exact ⟨_,Complex.ext rfl (by rw [rayMap_im,hz]; simp)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {B : ℝ}

private def weighted (f : ℂ → E) (z : ℂ) : E := (1-z) • f (rayMap z)

private theorem weighted_disk (h : UpperBound f B) :
    DiffContOnCl ℂ (weighted f) (ball 0 1) := by
  have hs : MapsTo rayMap (closedBall 0 1) {w : ℂ | 0 ≤ w.im} := by
    intro z hz
    have hn : ‖z‖ ≤ 1 := by simpa using mem_closedBall.mp hz
    change 0 ≤ (rayMap z).im
    rw [rayMap_im]
    exact div_nonneg (sub_nonneg.mpr (by nlinarith [norm_nonneg z])) (normSq_nonneg _)
  have hd {z : ℂ} (hz : z ≠ 1) : DifferentiableAt ℂ rayMap z :=
    ((differentiableAt_const _).mul ((differentiableAt_const _).add differentiableAt_id)).div
      ((differentiableAt_const _).sub differentiableAt_id) (sub_ne_zero.mpr hz.symm)
  have hn {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : z ≠ 1 := by
    intro he
    simp [he] at hz
  constructor
  · apply ((differentiable_const (1:ℂ)).sub differentiable_id).differentiableOn.smul
    apply h.hol.comp (fun _ hz => (hd (hn hz)).differentiableWithinAt)
    intro z hz
    have hm : ‖z‖ < 1 := by simpa using mem_ball.mp hz
    change 0 < (rayMap z).im
    rw [rayMap_im]
    exact div_pos (by nlinarith [norm_nonneg z]) (normSq_pos.mpr (sub_ne_zero.mpr (hn hz).symm))
  rw [closure_ball _ one_ne_zero]
  intro z hz
  by_cases he : z = 1
  · subst z
    rw [ContinuousWithinAt,show weighted f 1 = 0 by simp [weighted]]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hu : Tendsto (fun z : ℂ => ‖1-z‖ * B) (𝓝[closedBall (0:ℂ) 1] 1) (𝓝 0) := by
      have h₀ : Continuous (fun z : ℂ => ‖1-z‖ * B) := by fun_prop
      simpa using (h₀.continuousWithinAt (s := closedBall 0 1) (x := 1)).tendsto
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hu
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [weighted,norm_smul]
    exact mul_le_mul_of_nonneg_left (h.bound _ (hs hw)) (norm_nonneg _)
  exact (continuous_const.sub continuous_id).continuousWithinAt.smul
    ((h.cont _ (hs hz)).comp (hd he).continuousAt.continuousWithinAt hs)

theorem ray_zero [CompleteSpace E] {F : ℕ → ℂ → E} {A : ℕ → ℝ}
    (h : ∀ n, UpperBound (F n) (A n)) (hb : ∀ n, ∀ t : ℝ, ‖F n t‖ ≤ B)
    (he : ∀ t : ℝ, Tendsto (fun n => F n t) atTop (𝓝 0)) :
    Tendsto (fun n => F n I) atTop (𝓝 0) := by
  let g (n : ℕ) (t : ℝ) := weighted (F n) (circleMap 0 1 t)
  have hu (n : ℕ) : Continuous (g n) := by
    have hc := (weighted_disk (h n)).continuousOn
    rw [closure_ball _ one_ne_zero] at hc
    exact hc.comp_continuous (continuous_circleMap _ _) (circleMap_mem_closedBall _ zero_le_one)
  have ht : Tendsto (fun n => ∫ θ in Ioc 0 (2*π), g n θ) atTop (𝓝 0) := by
    rw [← integral_zero (G := E) (μ := volume.restrict (Ioc 0 (2*π)))]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2*B)
      (fun n => (hu n).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
    · refine .of_forall fun t => ?_
      obtain ⟨s,hs⟩ := rayMap_real t
      have hz : ‖circleMap 0 1 t‖ = 1 := by
        simp
      have hm : ‖1-circleMap 0 1 t‖ ≤ 2 := by
        simpa only [norm_one,hz,one_add_one_eq_two] using norm_sub_le (1:ℂ) (circleMap 0 1 t)
      rw [show g n t = (1-circleMap 0 1 t) • F n s by simp only [g,weighted,hs],norm_smul]
      exact mul_le_mul hm (hb n s) (norm_nonneg _) (by norm_num)
    refine .of_forall fun t => ?_
    obtain ⟨s,hs⟩ := rayMap_real t
    simpa only [g,weighted,hs,smul_zero] using (he s).const_smul (1-circleMap 0 1 t)
  have h₀ (n : ℕ) : (2*π)⁻¹ • (∫ θ in Ioc 0 (2*π), g n θ) = F n I := by
    have hd : DiffContOnCl ℂ (weighted (F n)) (ball 0 |(1:ℝ)|) := by
      rw [abs_one]; exact weighted_disk (h n)
    have hmean := hd.circleAverage
    rw [Real.circleAverage,intervalIntegral.integral_of_le (by positivity)] at hmean
    exact hmean.trans (by simp [weighted,rayMap])
  simpa only [h₀,smul_zero] using ht.const_smul (2*π)⁻¹

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
