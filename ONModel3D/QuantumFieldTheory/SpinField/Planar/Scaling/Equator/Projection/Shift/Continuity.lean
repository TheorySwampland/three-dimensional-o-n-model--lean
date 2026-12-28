module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Pair
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-!
# Continuity across the real edge by a fixed integrable majorant
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

open Critical QFTInfra.Foundation Inversion ConformalFieldTheory.Ward
open UniqueCFT.Diamond (minkowski time)
open scoped Real Topology


open MeasureTheory Complex UniqueCFT.Modular QFTInfra.WightmanAxiom Set Filter Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {g f : RealTest} {Δ c : ℝ} {z : ℂ}
    {p : Point 2 × Point 2}

private def cap : ContDiffBump (0 : Point 2) := ⟨1, 2, one_pos, one_lt_two⟩
private def cover : RealTest := cap.hasCompactSupport.toSchwartzMap cap.contDiff

private theorem cover_one {x : Point 2} (hx : x ∈ region) : cover x = 1 :=
  cap.one_of_mem_closedBall (norm_small hx)

private theorem estimate (hΔ : 0 ≤ Δ) (c : ℝ) (hg : Inside region g) (hf : Inside region f)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, |action Δ hf z.re x| ≤ C)
    (hp : minkowski (p.1-p.2) (p.1-p.2) ≠ 0) :
    ‖sample Δ c g hf z p‖ ≤ C * ‖ordered Δ c g cover p‖ := by
  by_cases hs : p ∈ box g (action Δ hf z.re)
  · have hy := (action_inside Δ hf z.re).2 hs.2
    rw [sample, pair, ordered, cover_one hy, ofReal_one, one_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_real (action Δ hf z.re p.2), Real.norm_eq_abs, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hb _)
      (vertical_bound hΔ c z.im (hg.2 hs.1) hy hp) (norm_nonneg _) hc) (norm_nonneg _)
  · rw [sample, outside hs, norm_zero]
    exact mul_nonneg hc (norm_nonneg _)

theorem sample_continuous (Δ c : ℝ) (hg : Inside region g) (hf : Inside region f)
    (hp : minkowski (p.1-p.2) (p.1-p.2) ≠ 0) :
    ContinuousOn (fun z => sample Δ c g hf z p) Borchers.strip := by
  by_cases hs : p.1 ∈ region ∧ p.2 ∈ region
  · have hm : MapsTo Complex.im Borchers.strip (Icc (0 : ℝ) π) := fun _ h => h
    exact continuousOn_const.mul
      ((continuous_ofReal.comp ((action_time Δ hf p.2).comp continuous_re)).continuousOn.mul
        ((vertical_continuous Δ c hs.1 hs.2 hp).comp continuous_im.continuousOn hm))
  · have hz (z : ℂ) : sample Δ c g hf z p = 0 :=
      outside (fun h => hs ⟨hg.2 h.1, (action_inside Δ hf z.re).2 h.2⟩) _
    simp only [hz]
    exact continuousOn_const

theorem continuous_matrix (ht : TwoPoint J Δ c) (hΔ : 0 ≤ Δ)
    (hg : Inside region g) (hf : Inside region f) :
    ContinuousOn (matrix Δ c g hf) Borchers.strip := by
  intro z hz
  obtain ⟨_, C, _, _, hc, hb⟩ := sweep Δ hf (isCompact_closedBall z.re 1)
  have hr : ∀ᶠ w in 𝓝[Borchers.strip] z, w.re ∈ closedBall z.re 1 :=
    continuous_re.continuousWithinAt.eventually (closedBall_mem_nhds _ one_pos)
  refine tendsto_integral_filter_of_dominated_convergence
    (F := sample Δ c g hf) (f := sample Δ c g hf z)
    (fun p => C * ‖ordered Δ c g cover p‖) ?_ ?_
    ((ht _ _ hg.1 (show HasCompactSupport ⇑cover from cap.hasCompactSupport)).1.norm.const_mul C) ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (sample_integrable ht hg hf hw).aestronglyMeasurable
  · filter_upwards [hr] with w hw
    filter_upwards [ae_regular] with p hp
    exact estimate hΔ c hg hf hc (hb _ hw).2 hp
  · filter_upwards [ae_regular] with p hp
    exact sample_continuous Δ c hg hf hp z hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
end
